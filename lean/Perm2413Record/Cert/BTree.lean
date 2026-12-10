/-!
# Fast Pure-Kernel Balanced Binary Trees (`BTree`)

Provides O(log N) total lookup inside Lean 4.36.0's pure kernel reducer (`decide +kernel`)
with zero Mathlib dependencies, plus an elementary inductive bound lemma (`BTree.all_get`).
-/

namespace Perm2413Record.Cert

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
  deriving Repr, DecidableEq

/-- Bit-indexed O(depth) lookup in a complete binary tree of height `depth`. -/
def BTree.get : Nat → BTree α → Nat → α
  | _, .leaf v, _ => v
  | 0, .node l _, _ => BTree.get 0 l 0
  | d + 1, .node l r, idx =>
    if (idx &&& (1 <<< d)) == 0 then
      BTree.get d l idx
    else
      BTree.get d r idx

/-- Universal predicate check over all leaves of a `BTree`. -/
def BTree.all (p : α → Bool) : BTree α → Bool
  | .leaf v => p v
  | .node l r => BTree.all p l && BTree.all p r

/-- If every leaf of `t` satisfies `p`, then `BTree.get d t idx` satisfies `p` for ALL `d, idx`. -/
theorem BTree.all_get {α : Type} (p : α → Bool) :
    ∀ (d : Nat) (t : BTree α) (idx : Nat), t.all p = true → p (BTree.get d t idx) = true
  | _, .leaf v, _, h => h
  | 0, .node l _, _, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    exact BTree.all_get p 0 l 0 h.1
  | d + 1, .node l r, idx, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    unfold BTree.get
    split
    · exact BTree.all_get p d l idx h.1
    · exact BTree.all_get p d r idx h.2

/-- Convenient specialization: if every leaf of `t : BTree Int` lies in `[-B, B]`,
    then every lookup `BTree.get d t idx` lies in `[-B, B]`. -/
theorem BTree.get_bounded (B : Int) (d : Nat) (t : BTree Int) (idx : Nat)
    (h : t.all (fun x => decide (-B ≤ x) && decide (x ≤ B)) = true) :
    -B ≤ BTree.get d t idx ∧ BTree.get d t idx ≤ B := by
  have hg := BTree.all_get (fun x => decide (-B ≤ x) && decide (x ≤ B)) d t idx h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  exact hg

end Perm2413Record.Cert
