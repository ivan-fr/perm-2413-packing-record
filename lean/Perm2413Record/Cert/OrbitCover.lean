import Perm2413Record.Cert.Tables

/-!
# Complete Pure-Kernel C_4-Orbit Coverage of All 5,040 Permutations in `S_7`

Proves unconditionally that every `H : Perm 7` rotates under `C_4` into one of the
1,272 canonical orbit representatives `hostAt hi` (`hi < 1272`), satisfies
`rot90P7^4 = id`, and preserves `count2413P7` under `rot90P7`.
-/

namespace Perm2413Record.Cert

open Perm2413Record

/-- Strict lexicographic comparison on `P7`. -/
def p7Lt (a b : P7) : Bool :=
  if a.v0 != b.v0 then decide (a.v0 < b.v0)
  else if a.v1 != b.v1 then decide (a.v1 < b.v1)
  else if a.v2 != b.v2 then decide (a.v2 < b.v2)
  else if a.v3 != b.v3 then decide (a.v3 < b.v3)
  else if a.v4 != b.v4 then decide (a.v4 < b.v4)
  else if a.v5 != b.v5 then decide (a.v5 < b.v5)
  else decide (a.v6 < b.v6)

/-- Lexicographic minimum of two `P7` tuples. -/
def p7Min (a b : P7) : P7 := if p7Lt a b then a else b

/-- Canonical (lexicographically minimal) representative in the `C_4`-orbit of `p`. -/
def canonP7 (p : P7) : P7 :=
  let p1 := rot90P7 p
  let p2 := rot90P7 p1
  let p3 := rot90P7 p2
  p7Min (p7Min p p1) (p7Min p2 p3)

/-- 12-step binary search for `target` in the sorted 1,272-entry table `hostsTree`. -/
def bsearchHost : Nat → Nat → Nat → P7 → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, target =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      if p7Lt (hostAt mid) target then bsearchHost fuel (mid + 1) hi target
      else bsearchHost fuel lo mid target

/-- Lookup the canonical `C_4`-orbit index `< 1272` of any `p : P7`. -/
def findHostIdx (p : P7) : Nat := bsearchHost 12 0 1271 (canonP7 p)

/-- Self-contained element removal (zero library-name dependence). -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: tl => if a = x then tl else a :: removeOne x tl

/-- List-based permutation generator `permsOfAux fuel xs` enumerating all permutations of `xs`. -/
def permsOfAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel + 1, xs =>
    xs.flatMap fun x => (permsOfAux fuel (removeOne x xs)).map (x :: ·)

def allPerms7Lists : List (List Nat) := permsOfAux 7 [0, 1, 2, 3, 4, 5, 6]

def listToP7 : List Nat → P7
  | [a, b, c, d, e, f, g] => ⟨a, b, c, d, e, f, g⟩
  | _ => ⟨0, 1, 2, 3, 4, 5, 6⟩

def checkOneOrbit (l : List Nat) : Bool :=
  let p := listToP7 l
  let p1 := rot90P7 p
  let p2 := rot90P7 p1
  let p3 := rot90P7 p2
  let p4 := rot90P7 p3
  let hi := findHostIdx p
  let h := hostAt hi
  decide (hi < 1272) &&
  (p4 == p) &&
  (count2413P7 p1 == count2413P7 p) &&
  (count2413P7 p2 == count2413P7 p) &&
  (count2413P7 p3 == count2413P7 p) &&
  (p == h || p1 == h || p2 == h || p3 == h)

theorem all_5040_orbits_covered : allPerms7Lists.all checkOneOrbit = true := by
  decide +kernel

private def isNodup : List Nat → Prop
  | [] => True
  | a :: tl => a ∉ tl ∧ isNodup tl

private theorem mem_removeOne_of_ne {x y : Nat} {xs : List Nat} (hmem : y ∈ xs) (hne : y ≠ x) :
    y ∈ removeOne x xs := by
  induction xs with
  | nil => cases hmem
  | cons a tl ih =>
    unfold removeOne
    split
    · rename_i hax
      cases hmem with
      | head => exact absurd hax hne
      | tail _ htl => exact htl
    · cases hmem with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih htl)

private theorem mem_permsOfAux : ∀ (n : Nat) (xs l : List Nat),
    l.length = n → isNodup l → (∀ y ∈ l, y ∈ xs) → l ∈ permsOfAux n xs
  | 0, _, [], _, _, _ => by simp [permsOfAux]
  | 0, _, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, _, [], hlen, _, _ => by simp at hlen
  | n + 1, xs, a :: tl, hlen, hnd, hsub => by
    simp only [permsOfAux, List.mem_flatMap, List.mem_map]
    have ha : a ∈ xs := hsub a (List.Mem.head _)
    have ha_not_tl : a ∉ tl := hnd.1
    have hnd_tl : isNodup tl := hnd.2
    have hsub_tl : ∀ y ∈ tl, y ∈ removeOne a xs := fun y hy =>
      mem_removeOne_of_ne (hsub y (List.Mem.tail _ hy)) (fun heq => ha_not_tl (heq ▸ hy))
    have hlen_tl : tl.length = n := by simp at hlen; exact hlen
    exact ⟨a, ha, tl, mem_permsOfAux n (removeOne a xs) tl hlen_tl hnd_tl hsub_tl, rfl⟩

/-- Every valid `H : Perm 7` appears in `allPerms7Lists`. -/
theorem perm7_mem_allPerms7Lists (H : Perm 7) :
    [(H.val 0).val, (H.val 1).val, (H.val 2).val, (H.val 3).val,
     (H.val 4).val, (H.val 5).val, (H.val 6).val] ∈ allPerms7Lists := by
  apply mem_permsOfAux 7 [0, 1, 2, 3, 4, 5, 6]
  · rfl
  · have hne : ∀ i j : Fin 7, i ≠ j → (H.val i).val ≠ (H.val j).val := by
      intro i j hij heq; exact hij (H.inj i j (Fin.ext heq))
    simp only [isNodup, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 0 6 (by decide)⟩,
            ⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide), hne 1 6 (by decide)⟩,
            ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 2 6 (by decide)⟩,
            ⟨hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide)⟩,
            ⟨hne 4 5 (by decide), hne 4 6 (by decide)⟩,
            hne 5 6 (by decide)⟩
  · intro y hy
    have hlt : y < 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      cases hy with
      | inl h => rw [h]; exact (H.val 0).isLt
      | inr hy => cases hy with
        | inl h => rw [h]; exact (H.val 1).isLt
        | inr hy => cases hy with
          | inl h => rw [h]; exact (H.val 2).isLt
          | inr hy => cases hy with
            | inl h => rw [h]; exact (H.val 3).isLt
            | inr hy => cases hy with
              | inl h => rw [h]; exact (H.val 4).isLt
              | inr hy => cases hy with
                | inl h => rw [h]; exact (H.val 5).isLt
                | inr h => rw [h]; exact (H.val 6).isLt
    have hmem7 : ∀ z : Nat, z < 7 → z ∈ [0, 1, 2, 3, 4, 5, 6] := by
      intro z hz
      match z, hz with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
      | 6, _ => decide
    exact hmem7 y hlt

end Perm2413Record.Cert
