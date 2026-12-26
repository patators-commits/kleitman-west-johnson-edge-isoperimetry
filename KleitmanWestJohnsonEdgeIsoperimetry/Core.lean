module

public import KleitmanWestJohnsonEdgeIsoperimetry.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

open Finset

set_option maxHeartbeats 800000

variable {n r m k : ℕ}

lemma memJL {a : Finset (Fin n)} :
    a ∈ JLayer n r ↔ a.card = r := by
  simp [JLayer, mem_powersetCard]

lemma sizeJL (n r : ℕ) : (JLayer n r).card = n.choose r := by
  simp [JLayer, card_powersetCard]

lemma attained {F : JFamily n} (h : F ∈ kUniformFamilies n r m) :
    adjacentPairsCount n r F ≤ kleitmanWestMax n r m :=
  Finset.le_sup (f := adjacentPairsCount n r) h

-- 1. Арифметика пар и треугольников.

lemma pascalJ (a i : ℕ) :
    (a + 1).choose (i + 1) = a.choose (i + 1) + a.choose i := by
  rw [Nat.choose_succ_succ] <;> first | rfl | exact Nat.add_comm _ _

lemma stepTwo (a : ℕ) :
    (a + 1).choose 2 = a.choose 2 + a := by
  simpa only [Nat.choose_one_right] using pascalJ a 1

lemma twiceChoose (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change 2 * (a + 1).choose 2 + (a + 1) = (a + 1) * (a + 1)
    rw [stepTwo a]
    linarith only [ih]

lemma triangleCount (a : ℕ) :
    a * (a - 1).choose 2 = 3 * a.choose 3 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases a with
    | zero => rfl
    | succ j =>
      change (j + 1) * j.choose 2 = 3 * (j + 1).choose 3 at ih
      change (j + 1 + 1) * (j + 1).choose 2 = 3 * (j + 1 + 1).choose 3
      have hp : (j + 1 + 1).choose 3 =
          (j + 1).choose 3 + (j + 1).choose 2 := pascalJ (j + 1) 2
      rw [hp, stepTwo j]
      linarith only [ih, twiceChoose j]

lemma offCount {α : Type} [DecidableEq α] (s : Finset α) :
    s.offDiag.card = 2 * s.card.choose 2 := by
  let d := fun x : α => (x, x)
  have hi : Function.Injective d := by
    intro x y h
    exact congrArg Prod.fst h
  have hd : Disjoint s.offDiag (s.image d) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact (mem_offDiag.mp hp).2.2 rfl
  have he : s.offDiag ∪ s.image d = s ×ˢ s := by
    apply Finset.ext
    intro p
    rw [mem_union, mem_offDiag, mem_product]
    constructor
    · rintro (⟨hx, hy, _⟩ | hp)
      · exact ⟨hx, hy⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        exact ⟨hx, hx⟩
    · rintro ⟨hx, hy⟩
      by_cases h : p.1 = p.2
      · exact Or.inr (mem_image.mpr ⟨p.1, hx, Prod.ext rfl h⟩)
      · exact Or.inl ⟨hx, hy, h⟩
  have hc := congrArg Finset.card he
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi, card_product] at hc
  exact Nat.add_right_cancel (hc.trans (twiceChoose s.card).symm)

lemma filterSum {α : Type} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem kleitmanWestMax_le_choose_two (n r m : ℕ) :
    kleitmanWestMax n r m ≤ m.choose 2 := by
  refine Finset.sup_le_iff.mpr ?_
  intro F hF
  have hc := (mem_powersetCard.mp hF).2
  have hp : (jPairs n r F).card ≤ F.offDiag.card :=
    card_le_card (filter_subset _ _)
  rw [offCount, hc] at hp
  unfold adjacentPairsCount
  omega

theorem kleitmanWestMax_of_gt (h : n.choose r < m) :
    kleitmanWestMax n r m = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le_iff.mpr ?_
  intro F hF
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hF
  have hh := card_le_card hs
  rw [hc, sizeJL] at hh
  omega

-- 2. Двойной подсчёт по нижней тени.

lemma shadow {F : JFamily n} (hf : F ⊆ JLayer n (k + 1)) :
    adjacentPairsCount n (k + 1) F =
      (∑ s ∈ JLayer n k, (through F s).choose 2) ∧
    (∑ s ∈ JLayer n k, through F s) = F.card * (k + 1) := by
  have cnt (a : Finset (Fin n)) :
      ((JLayer n k).filter fun s => s ⊆ a).card = a.card.choose k := by
    have e : (JLayer n k).filter (fun s => s ⊆ a) = a.powersetCard k := by
      ext s
      rw [mem_filter, memJL, mem_powersetCard]
      exact and_comm
    rw [e, card_powersetCard]
  have cap (s a b : Finset (Fin n)) :
      s ⊆ a ∩ b ↔ s ⊆ a ∧ s ⊆ b := by
    constructor
    · intro h
      exact ⟨fun _ hx => (mem_inter.mp (h hx)).1,
        fun _ hx => (mem_inter.mp (h hx)).2⟩
    · rintro ⟨ha, hb⟩ x hx
      exact mem_inter.mpr ⟨ha hx, hb hx⟩
  have e : (jPairs n (k + 1) F).card =
      2 * ∑ s ∈ JLayer n k, (through F s).choose 2 := by
    unfold jPairs
    rw [filterSum]
    calc
      _ = ∑ p ∈ F.offDiag,
          ((JLayer n k).filter fun s => s ⊆ p.1 ∩ p.2).card := by
        refine sum_congr rfl ?_
        rintro ⟨a, b⟩ hp
        obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
        have ca : a.card = k + 1 := memJL.mp (hf ha)
        have cb : b.card = k + 1 := memJL.mp (hf hb)
        have hl : (a ∩ b).card ≤ k := by
          by_contra hn
          have la : a ∩ b = a :=
            eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have lb : a ∩ b = b :=
            eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hab (la.symm.trans lb)
        rw [cnt]
        change (if (a ∩ b).card + 1 = k + 1 then 1 else 0) =
          (a ∩ b).card.choose k
        split
        · rw [show (a ∩ b).card = k by omega, Nat.choose_self]
        · exact (Nat.choose_eq_zero_of_lt
            (show (a ∩ b).card < k by omega)).symm
      _ = ∑ s ∈ JLayer n k,
          (F.offDiag.filter fun p => s ⊆ p.1 ∩ p.2).card := by
        simp only [filterSum]
        rw [sum_comm]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro s _
        have he : F.offDiag.filter (fun p => s ⊆ p.1 ∩ p.2) =
            (F.filter fun a => s ⊆ a).offDiag := by
          apply Finset.ext
          rintro ⟨a, b⟩
          simp only [mem_filter, mem_offDiag, cap,
            and_assoc, and_left_comm, and_comm]
        rw [he]
        exact offCount _
  constructor
  · unfold adjacentPairsCount
    rw [e]
    omega
  · calc
      _ = ∑ a ∈ F, ((JLayer n k).filter fun s => s ⊆ a).card := by
        simp only [through, filterSum]
        rw [sum_comm]
      _ = ∑ _a ∈ F, (k + 1) := by
        refine sum_congr rfl ?_
        intro a ha
        rw [cnt, memJL.mp (hf ha)]
        have hnext (i : ℕ) : (i + 1).choose i = i + 1 := by
          induction i with
          | zero => rfl
          | succ i ih =>
            change (i + 1 + 1).choose (i + 1) = i + 1 + 1
            rw [pascalJ, Nat.choose_self, ih]
            omega
        exact hnext k
      _ = _ := by simp

lemma oneUp (u s : Finset (Fin n)) (hs : s ⊆ u) :
    through (u.powersetCard (s.card + 1)) s = u.card - s.card := by
  let f := fun x => insert x s
  have ins {a : Finset (Fin n)} {x : Fin n} (hx : x ∈ a) (ha : s ⊆ a) :
      f x ⊆ a := by
    intro y hy
    rcases mem_insert.mp hy with h | h
    · exact h.symm ▸ hx
    · exact ha h
  have hi : Set.InjOn f ↑(u \ s) := by
    intro x hx y _ he
    have h : x ∈ f y := by rw [← he]; simp [f]
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hx).2
  have e : (u.powersetCard (s.card + 1)).filter (fun a => s ⊆ a) =
      (u \ s).image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨hp, hsa⟩ := mem_filter.mp ha
      obtain ⟨hau, hc⟩ := mem_powersetCard.mp hp
      have hd : (a \ s).card = 1 := by
        rw [card_sdiff_of_subset hsa, hc]
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hd
      have hh : x ∈ a \ s := by rw [hx]; simp
      obtain ⟨hxa, hxs⟩ := mem_sdiff.mp hh
      refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hau hxa, hxs⟩, ?_⟩
      exact eq_of_subset_of_card_le (ins hxa hsa) (by simp [f, hxs, hc])
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨hu, hn⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨ins hu hs, by simp [f, hn]⟩, subset_insert _ _⟩
  unfold through
  rw [e, card_image_of_injOn hi, card_sdiff_of_subset hs]

theorem two_mul_kleitmanWestMax_le (n r m : ℕ) :
    2 * kleitmanWestMax n r m ≤ m * r * (n - r) := by
  suffices kleitmanWestMax n r m ≤ m * r * (n - r) / 2 by omega
  refine Finset.sup_le_iff.mpr ?_
  intro F hF
  obtain ⟨hf, hc⟩ := mem_powersetCard.mp hF
  cases r with
  | zero => simp [adjacentPairsCount, jPairs]
  | succ k =>
    obtain ⟨he, hm⟩ := shadow (k := k) hf
    have bound : 2 * adjacentPairsCount n (k + 1) F ≤
        m * (k + 1) * (n - (k + 1)) := by
      rw [he, mul_sum, ← hc, ← hm, sum_mul]
      apply Finset.sum_le_sum
      intro s h
      have hu := oneUp (univ : Finset (Fin n)) s (subset_univ s)
      rw [card_univ, Fintype.card_fin, memJL.mp h] at hu
      have hd : through F s ≤ n - k := by
        rw [← hu]
        apply card_le_card
        intro a ha
        obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hf h₁, h₂⟩
      have hh := Nat.mul_le_mul_left (through F s)
        (show through F s ≤ (n - (k + 1)) + 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hh
      have ht := twiceChoose (through F s)
      omega
    omega

-- 3. Одноэлементный слой и дополнение вершин.

theorem kleitmanWestMax_one (n m : ℕ) (hm : m ≤ n) :
    kleitmanWestMax n 1 m = m.choose 2 := by
  apply le_antisymm (kleitmanWestMax_le_choose_two n 1 m)
  have hv : m ≤ (JLayer n 1).card := by
    rw [sizeJL, Nat.choose_one_right]
    exact hm
  obtain ⟨F, hf, hc⟩ := exists_subset_card_eq hv
  have h0 : JLayer n 0 = {∅} := by
    ext a
    rw [memJL]
    simp
  have he := (shadow (k := 0) hf).1
  have e : adjacentPairsCount n 1 F = m.choose 2 := by
    simpa [h0, through, hc] using he
  exact e.ge.trans (attained (mem_powersetCard.mpr ⟨hf, hc⟩))

lemma dualLe (n r m : ℕ) :
    kleitmanWestMax n r m ≤ kleitmanWestMax n (n - r) m := by
  let c := fun a : Finset (Fin n) => univ \ a
  have inv : Function.Involutive c := by
    intro a
    ext x
    simp [c]
  have cc (a : Finset (Fin n)) : (c a).card = n - a.card := by
    simp [c, card_sdiff_of_subset (subset_univ a)]
  refine Finset.sup_le_iff.mpr ?_
  intro F hF
  obtain ⟨hf, hc⟩ := mem_powersetCard.mp hF
  have hg : F.image c ∈ kUniformFamilies n (n - r) m := by
    refine mem_powersetCard.mpr ⟨?_,
      (card_image_of_injective _ inv.injective).trans hc⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [memJL, cc, memJL.mp (hf ha)]
  refine le_trans ?_ (attained hg)
  let d := fun p : Finset (Fin n) × Finset (Fin n) => (c p.1, c p.2)
  have inj : Function.Injective d := by
    intro p q h
    exact Prod.ext (inv.injective (congrArg Prod.fst h))
      (inv.injective (congrArg Prod.snd h))
  have sub : (jPairs n r F).image d ⊆ jPairs n (n - r) (F.image c) := by
    intro p hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hp
    obtain ⟨ho, he⟩ := mem_filter.mp hab
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp ho
    refine mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_image_of_mem c ha, mem_image_of_mem c hb,
        fun h => hn (inv.injective h)⟩, ?_⟩
    have ca : a.card = r := memJL.mp (hf ha)
    have cb : b.card = r := memJL.mp (hf hb)
    have hu := card_union_add_card_inter a b
    have ub : (a ∪ b).card ≤ n := by
      simpa using card_le_card (subset_univ (a ∪ b))
    have cap : c a ∩ c b = c (a ∪ b) := by
      ext x
      by_cases h : x ∈ a <;> simp [c, h]
    change (a ∩ b).card + 1 = r at he
    change (c a ∩ c b).card + 1 = n - r
    rw [cap, cc]
    omega
  have h := card_le_card sub
  rw [card_image_of_injective _ inj] at h
  unfold adjacentPairsCount
  omega

theorem kleitmanWestMax_compl (n r m : ℕ) (hr : r ≤ n) :
    kleitmanWestMax n (n - r) m = kleitmanWestMax n r m := by
  apply le_antisymm _ (dualLe n r m)
  simpa only [Nat.sub_sub_self hr] using dualLe n (n - r) m

theorem kleitmanWestMax_sub_one (n m : ℕ) (hm : m ≤ n) :
    kleitmanWestMax n (n - 1) m = m.choose 2 := by
  by_cases h : 1 ≤ n
  · rw [kleitmanWestMax_compl n 1 m h, kleitmanWestMax_one n m hm]
  · have e : m = 0 := by omega
    subst m
    exact Nat.eq_zero_of_le_zero (kleitmanWestMax_le_choose_two n (n - 1) 0)

-- 4. Степени вершин и явные графы-свидетели.

lemma degrees {F : JFamily n} (hf : F ⊆ JLayer n 2) :
    adjacentPairsCount n 2 F = (∑ x : Fin n, (vdeg F x).choose 2) ∧
    (∑ x : Fin n, vdeg F x) = F.card * 2 := by
  have e : JLayer n 1 =
      univ.image (fun x : Fin n => ({x} : Finset (Fin n))) := by
    ext a
    rw [memJL, card_eq_one, mem_image]
    exact ⟨fun ⟨x, h⟩ => ⟨x, mem_univ _, h.symm⟩,
      fun ⟨x, _, h⟩ => ⟨x, h.symm⟩⟩
  have hi : Set.InjOn (fun x : Fin n => ({x} : Finset (Fin n)))
      ↑(univ : Finset (Fin n)) := by
    intro x _ y _ h
    simpa using h
  simpa only [e, sum_image hi, through, singleton_subset_iff, vdeg]
    using shadow (k := 1) hf

theorem adjacentPairsCount_two_eq_sum_choose_deg
    (F : JFamily n) (hF : F ∈ kUniformFamilies n 2 m) :
    adjacentPairsCount n 2 F =
      ∑ x : Fin n, ((F.filter fun a => x ∈ a).card).choose 2 :=
  (degrees (mem_powersetCard.mp hF).1).1

lemma degreeUnion {F G : JFamily n} (hd : Disjoint F G)
    (x : Fin n) : vdeg (F ∪ G) x = vdeg F x + vdeg G x := by
  unfold vdeg
  rw [filter_union]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp hd (mem_filter.mp ha).1 (mem_filter.mp hb).1

lemma completeDegree (s : Finset (Fin n)) (x : Fin n) :
    vdeg (s.powersetCard 2) x = if x ∈ s then s.card - 1 else 0 := by
  split
  · rename_i hx
    simpa only [through, vdeg, card_singleton, singleton_subset_iff]
      using oneUp s {x} (singleton_subset_iff.mpr hx)
  · rename_i hx
    have e : (s.powersetCard 2).filter (fun a => x ∈ a) = ∅ := by
      ext a
      constructor
      · intro ha
        obtain ⟨hp, h⟩ := mem_filter.mp ha
        exact (hx ((mem_powersetCard.mp hp).1 h)).elim
      · simp
    rw [vdeg, e, card_empty]

lemma indicatorSum (s : Finset (Fin n)) (a : ℕ) :
    (∑ x : Fin n, if x ∈ s then a else 0) = s.card * a := by
  have h : univ.filter (fun x => x ∈ s) = s := by ext x; simp
  rw [← sum_filter, h]
  simp

lemma cliqueWitness (s : Finset (Fin n)) :
    s.powersetCard 2 ∈ kUniformFamilies n 2 (s.card.choose 2) ∧
    adjacentPairsCount n 2 (s.powersetCard 2) = 3 * s.card.choose 3 := by
  have hs : s.powersetCard 2 ⊆ JLayer n 2 :=
    fun _ ha => memJL.mpr (mem_powersetCard.mp ha).2
  refine ⟨mem_powersetCard.mpr ⟨hs, by rw [card_powersetCard]⟩, ?_⟩
  rw [(degrees hs).1]
  have loc (x : Fin n) : (vdeg (s.powersetCard 2) x).choose 2 =
      if x ∈ s then (s.card - 1).choose 2 else 0 := by
    rw [completeDegree]
    split <;> rfl
  simp only [loc, indicatorSum, triangleCount]

lemma outside (s : Finset (Fin n)) (h : s.card < n) :
    ∃ w : Fin n, w ∉ s := by
  have hp : 0 < ((univ : Finset (Fin n)) \ s).card := by
    rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hp
  exact ⟨w, (mem_sdiff.mp hw).2⟩

lemma joinWitness (s t : Finset (Fin n)) (w : Fin n)
    (hs : w ∉ s) (ht : w ∉ t) :
    ∃ F ∈ kUniformFamilies n 2 (s.card.choose 2 + t.card),
      adjacentPairsCount n 2 F =
        3 * s.card.choose 3 + (s ∩ t).card * (s.card - 1) + t.card.choose 2 := by
  let C := s.powersetCard 2
  let f := fun x => ({w, x} : Finset (Fin n))
  let D := t.image f
  have hi : Set.InjOn f ↑t := by
    intro a ha b _ h
    have ne : a ≠ w := by intro e; subst a; exact ht ha
    have hit : a ∈ f b := by rw [← h]; simp [f]
    simpa [f, ne] using hit
  have hd (a : Finset (Fin n)) (ha : a ∈ D) :
      w ∈ a ∧ a.card = 2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have ne : w ≠ x := by intro e; subst x; exact ht hx
    simp [f, ne]
  have dis : Disjoint C D := by
    apply disjoint_left.mpr
    intro a ha hb
    exact hs ((mem_powersetCard.mp ha).1 (hd a hb).1)
  have sub : C ∪ D ⊆ JLayer n 2 := by
    intro a ha
    apply memJL.mpr
    rcases mem_union.mp ha with h | h
    · exact (mem_powersetCard.mp h).2
    · exact (hd a h).2
  refine ⟨C ∪ D, mem_powersetCard.mpr ⟨sub, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint dis]
    unfold C D
    rw [card_powersetCard, card_image_of_injOn hi]
  · have dd (x : Fin n) :
        vdeg D x = if x = w then t.card else if x ∈ t then 1 else 0 := by
      unfold vdeg D
      rw [filterSum, sum_image hi]
      by_cases h : x = w
      · simp [f, h]
      · simp [f, h, sum_ite_eq]
    have loc (x : Fin n) : (vdeg (C ∪ D) x).choose 2 =
        (if x ∈ s then (s.card - 1).choose 2 else 0) +
        (if x ∈ s ∩ t then s.card - 1 else 0) +
        (if x = w then t.card.choose 2 else 0) := by
      rw [degreeUnion dis, dd]
      unfold C
      rw [completeDegree]
      by_cases hw : x = w
      · subst x
        simp [hs, ht]
      · by_cases ha : x ∈ s <;> by_cases hb : x ∈ t <;>
          simp [hw, ha, hb, stepTwo]
    rw [(degrees sub).1]
    simp only [loc, sum_add_distrib, indicatorSum, triangleCount]
    simp [sum_ite_eq']

theorem kleitmanWestMax_star (n m : ℕ) (hm : m + 1 ≤ n) :
    kleitmanWestMax n 2 m = m.choose 2 := by
  apply le_antisymm (kleitmanWestMax_le_choose_two n 2 m)
  have h : m ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, _, hc⟩ := exists_subset_card_eq h
  obtain ⟨w, hw⟩ := outside t (by omega)
  obtain ⟨F, hf, he⟩ := joinWitness ∅ t w (by simp) hw
  have hf' : F ∈ kUniformFamilies n 2 m := by simpa [hc] using hf
  have he' : adjacentPairsCount n 2 F = m.choose 2 := by simpa [hc] using he
  exact he'.ge.trans (attained hf')

theorem kleitmanWestMax_clique (n k : ℕ) (hk : k ≤ n) :
    3 * k.choose 3 ≤ kleitmanWestMax n 2 (k.choose 2) := by
  obtain ⟨s, _, hc⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hk)
  obtain ⟨hf, he⟩ := cliqueWitness s
  rw [hc] at hf he
  exact he.ge.trans (attained hf)

theorem kleitmanWestMax_full (n : ℕ) :
    kleitmanWestMax n 2 (n.choose 2) = 3 * n.choose 3 := by
  apply le_antisymm _ (kleitmanWestMax_clique n n le_rfl)
  refine Finset.sup_le_iff.mpr ?_
  intro F hf
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hf
  have e := eq_of_subset_of_card_le hs (by rw [hc, sizeJL])
  rw [e]
  simpa [JLayer] using (cliqueWitness (univ : Finset (Fin n))).2.le

-- 5. Дополнение семейства внутри J(n,2).

lemma balance (a b n : ℕ) (h : a + b = n - 1) :
    2 * a.choose 2 + (n - 2) * b =
      2 * b.choose 2 + (n - 2) * a := by
  by_cases hn : n ≤ 1
  · rw [show a = 0 by omega, show b = 0 by omega]
  · have e : n - 2 + 1 = a + b := by omega
    have hm (x : ℕ) : (n - 2 + 1) * x = (a + b) * x := by rw [e]
    linarith only [hm a, hm b, twiceChoose a, twiceChoose b]

theorem adjacentPairsCount_family_compl {F : JFamily n}
    (hf : F ⊆ JLayer n 2) :
    adjacentPairsCount n 2 (JLayer n 2 \ F) + (n - 2) * F.card =
      adjacentPairsCount n 2 F + (n - 2) * (JLayer n 2 \ F).card := by
  let G := JLayer n 2 \ F
  have hg : G ⊆ JLayer n 2 := fun _ ha => (mem_sdiff.mp ha).1
  have dis : Disjoint F G := disjoint_left.mpr
    fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hu : F ∪ G = JLayer n 2 := by
    ext a
    by_cases ha : a ∈ F
    · simp [ha, hf ha]
    · simp [G, ha]
  have part (x : Fin n) : vdeg F x + vdeg G x = n - 1 := by
    rw [← degreeUnion dis, hu]
    simpa [JLayer] using completeDegree (univ : Finset (Fin n)) x
  obtain ⟨ef, mf⟩ := degrees hf
  obtain ⟨eg, mg⟩ := degrees hg
  have h :
      (∑ x : Fin n, (2 * (vdeg F x).choose 2 + (n - 2) * vdeg G x)) =
      ∑ x : Fin n, (2 * (vdeg G x).choose 2 + (n - 2) * vdeg F x) :=
    sum_congr rfl fun x _ => balance _ _ _ (part x)
  simp only [sum_add_distrib, ← mul_sum, ← ef, ← eg, mf, mg] at h
  change adjacentPairsCount n 2 G + (n - 2) * F.card =
    adjacentPairsCount n 2 F + (n - 2) * G.card
  linarith only [h]

-- 6. Треугольное разложение и двусторонняя оценка.

theorem qRow_spec (m : ℕ) :
    (qRow m).choose 2 ≤ m ∧ m < (qRow m + 1).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [qRow]
    split
    · omega
    · rw [stepTwo (qRow m + 1)]
      omega

theorem quasiclique_witness (n m : ℕ) (hm : m ≤ n.choose 2) :
    ∃ F ∈ kUniformFamilies n 2 m,
      adjacentPairsCount n 2 F = qc_formula m := by
  by_cases hz : m = 0
  · subst m
    obtain ⟨hf, he⟩ := cliqueWitness (∅ : Finset (Fin n))
    exact ⟨(∅ : Finset (Fin n)).powersetCard 2, hf, he⟩
  let k := qRow m
  let t := m - k.choose 2
  have hq : k.choose 2 ≤ m ∧ m < (k + 1).choose 2 := qRow_spec m
  rw [stepTwo k] at hq
  have eq : k.choose 2 + t = m := Nat.add_sub_of_le hq.1
  have ht : t < k := by omega
  have kn : k ≤ n := by
    by_contra h
    have hn : n ≠ 0 := by
      intro e
      subst n
      exact hz (Nat.eq_zero_of_le_zero hm)
    have mono (a b : ℕ) (hab : a ≤ b) : a.choose 2 ≤ b.choose 2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        change a.choose 2 ≤ (a + d + 1).choose 2
        rw [stepTwo (a + d)]
        omega
    have hle := mono (n + 1) k (by omega)
    rw [stepTwo n] at hle
    omega
  obtain ⟨s, _, cs⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa using kn)
  by_cases ht0 : t = 0
  · obtain ⟨hf, he⟩ := cliqueWitness s
    rw [cs] at hf he
    have em : m = k.choose 2 := by omega
    refine ⟨s.powersetCard 2, ?_, ?_⟩
    · rwa [em]
    · change adjacentPairsCount n 2 (s.powersetCard 2) =
        3 * k.choose 3 + t * (k - 1) + t.choose 2
      simpa [ht0] using he
  · have lt : k < n := by
      by_contra h
      have e : k = n := by omega
      rw [e] at eq
      omega
    obtain ⟨w, hw⟩ := outside s (by omega)
    obtain ⟨u, hu, cu⟩ := exists_subset_card_eq (show t ≤ s.card by omega)
    have iw : w ∉ u := fun h => hw (hu h)
    obtain ⟨F, hf, he⟩ := joinWitness s u w hw iw
    have inter : s ∩ u = u := by
      ext x
      rw [mem_inter]
      exact ⟨And.right, fun h => ⟨hu h, h⟩⟩
    rw [cs, cu, eq] at hf
    rw [inter, cs, cu] at he
    exact ⟨F, hf, he⟩

theorem quasistar_witness (n m : ℕ) (hm : m ≤ n.choose 2) :
    (∃ G ∈ kUniformFamilies n 2 m,
      adjacentPairsCount n 2 G = f_star n m) ∧
    f_star n m + (n - 2) * (n.choose 2 - m) =
      qc_formula (n.choose 2 - m) + (n - 2) * m := by
  obtain ⟨F, hf, ef⟩ :=
    quasiclique_witness n (n.choose 2 - m) (Nat.sub_le _ _)
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hf
  let G := JLayer n 2 \ F
  have cg : G.card = m := by
    unfold G
    rw [card_sdiff_of_subset hs, sizeJL, hc, Nat.sub_sub_self hm]
  have hg : G ∈ kUniformFamilies n 2 m :=
    mem_powersetCard.mpr ⟨fun _ ha => (mem_sdiff.mp ha).1, cg⟩
  have e := adjacentPairsCount_family_compl hs
  change adjacentPairsCount n 2 G + (n - 2) * F.card =
    adjacentPairsCount n 2 F + (n - 2) * G.card at e
  rw [hc, ef, cg] at e
  have es : f_star n m = adjacentPairsCount n 2 G := by
    unfold f_star
    split
    · rw [← e, Nat.add_sub_cancel]
    · contradiction
  exact ⟨⟨G, hg, es.symm⟩, by rw [es]; exact e⟩

theorem kleitmanWestMax_two_fork (n m : ℕ) :
    max (f_clique n m) (f_star n m) ≤ kleitmanWestMax n 2 m ∧
    kleitmanWestMax n 2 m ≤ min (m.choose 2) (m * (n - 2)) := by
  constructor
  · by_cases hm : m ≤ n.choose 2
    · obtain ⟨F, hf, ef⟩ := quasiclique_witness n m hm
      obtain ⟨G, hg, eg⟩ := (quasistar_witness n m hm).1
      apply max_le
      · simpa [f_clique, hm, ef] using attained hf
      · rw [← eg]
        exact attained hg
    · simp [f_clique, f_star, hm]
  · refine le_min (kleitmanWestMax_le_choose_two n 2 m) ?_
    have h := two_mul_kleitmanWestMax_le n 2 m
    rw [show m * 2 * (n - 2) = 2 * (m * (n - 2)) by ring] at h
    omega
