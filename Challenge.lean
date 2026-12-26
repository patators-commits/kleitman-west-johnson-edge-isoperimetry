module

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

abbrev JFamily (n : ℕ) := Finset (Finset (Fin n))

abbrev JLayer (n r : ℕ) : JFamily n :=
  (univ : Finset (Fin n)).powersetCard r

abbrev kUniformFamilies (n r m : ℕ) : Finset (JFamily n) :=
  (JLayer n r).powersetCard m

abbrev jPairs (n r : ℕ) (F : JFamily n) :=
  F.offDiag.filter fun p => (p.1 ∩ p.2).card + 1 = r

def adjacentPairsCount (n r : ℕ) (F : JFamily n) : ℕ :=
  (jPairs n r F).card / 2

def kleitmanWestMax (n r m : ℕ) : ℕ :=
  (kUniformFamilies n r m).sup (adjacentPairsCount n r)

variable {n r m k : ℕ}

def through (F : JFamily n) (s : Finset (Fin n)) : ℕ :=
  (F.filter fun a => s ⊆ a).card

def vdeg (F : JFamily n) (x : Fin n) : ℕ :=
  (F.filter fun a => x ∈ a).card

def qRow : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if m + 1 < (qRow m + 1).choose 2 then qRow m else qRow m + 1

def qc_formula (m : ℕ) : ℕ :=
  let k := qRow m
  let t := m - k.choose 2
  3 * k.choose 3 + t * (k - 1) + t.choose 2

def f_clique (n m : ℕ) : ℕ :=
  if m ≤ n.choose 2 then qc_formula m else 0

def f_star (n m : ℕ) : ℕ :=
  if m ≤ n.choose 2 then
    qc_formula (n.choose 2 - m) + (n - 2) * m -
      (n - 2) * (n.choose 2 - m)
  else 0

theorem quasistar_witness (n m : ℕ) (hm : m ≤ n.choose 2) :
    (∃ G ∈ kUniformFamilies n 2 m,
      adjacentPairsCount n 2 G = f_star n m) ∧
    f_star n m + (n - 2) * (n.choose 2 - m) =
      qc_formula (n.choose 2 - m) + (n - 2) * m := by
  sorry

theorem kleitmanWestMax_two_fork (n m : ℕ) :
    max (f_clique n m) (f_star n m) ≤ kleitmanWestMax n 2 m ∧
    kleitmanWestMax n 2 m ≤ min (m.choose 2) (m * (n - 2)) := by
  sorry
