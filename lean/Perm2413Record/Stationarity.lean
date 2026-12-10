import Perm2413Record.RotationAndBinom

/-!
# Exact Finite Delete-and-Duplicate Lemma & Order-7 Vertex-Stationarity Bound

100% pure Lean 4.36.0 core (zero Mathlib, zero permutons, zero Regularity Lemma):
- `delDup σ u v`: elementary permutation obtained by deleting point `v` and duplicating point `u`.
- `deg2413_diff_le`: for every maximizer `σ : Perm n` of `count2413` and every `u, v : Fin n`,
  `deg2413 σ u ≤ deg2413 σ v + 6 * n ^ 2`.
- `deg2413_balance`: `|n * deg2413 σ v - 4 * count2413 σ| ≤ 6 * n ^ 3`.
- `sumInc7_statSingle_bound`: for every maximizer `σ : Perm n` (`1 ≤ n`),
  `-(15 * maxStatBound * n ^ 6) ≤ sumInc7 n (fun W => statSingle (standardizeP7 (subRawP7 σ W)))`.
-/

namespace Perm2413Record

open Perm2413Record.Cert

-- ============================================================================
-- 1. Rank-Standardization of Any Injection `f : Fin n → Nat`
-- ============================================================================

private def rankOfNat {n : Nat} (f : Fin n → Nat) (x : Nat) : Nat :=
  sumNat n fun j => if f j < x then 1 else 0

private theorem rankOfNat_lt_n {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    rankOfNat f (f i) < n := by
  unfold rankOfNat
  have hle : ∀ j : Fin n, (if f j < f i then 1 else 0) + (if j = i then 1 else 0) ≤ 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte, Nat.add_zero]; split <;> omega
  have hs := sumNat_le hle
  rw [sumNat_add, sumNat_single, sumNat_const, Nat.mul_one] at hs
  omega

private theorem rankOfNat_lt_of_lt {n : Nat} (f : Fin n → Nat) (i j : Fin n) (hlt : f i < f j) :
    rankOfNat f (f i) < rankOfNat f (f j) := by
  unfold rankOfNat
  have hle : ∀ k : Fin n,
      (if f k < f i then 1 else 0) + (if k = i then 1 else 0) ≤ (if f k < f j then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [hlt]
    · simp only [hk, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega
  have hs := sumNat_le hle
  rw [sumNat_add, sumNat_single] at hs
  omega

private def standardizeInj {n : Nat} (f : Fin n → Nat) (hinj : ∀ i j, f i = f j → i = j) : Perm n where
  val i := ⟨rankOfNat f (f i), rankOfNat_lt_n f i⟩
  inj i j heq := by
    have hv : rankOfNat f (f i) = rankOfNat f (f j) := congrArg Fin.val heq
    by_cases hij : f i = f j
    · exact hinj i j hij
    · by_cases hlt : f i < f j
      · have := rankOfNat_lt_of_lt f i j hlt; omega
      · have := rankOfNat_lt_of_lt f j i (by omega); omega

private theorem standardizeInj_lt_iff {n : Nat} (f : Fin n → Nat) (hinj : ∀ i j, f i = f j → i = j)
    (i j : Fin n) :
    ((standardizeInj f hinj).val i).val < ((standardizeInj f hinj).val j).val ↔ f i < f j := by
  dsimp [standardizeInj]
  constructor
  · intro hlt
    by_cases h : f i < f j
    · exact h
    · by_cases heq : f i = f j
      · rw [heq] at hlt; omega
      · have := rankOfNat_lt_of_lt f j i (by omega); omega
  · exact rankOfNat_lt_of_lt f i j

-- ============================================================================
-- 2. Finite Delete-and-Duplicate Construction (`delDup`)
-- ============================================================================

/-- Slot index of the duplicate copy of `u` when deleting `v` (`u ≠ v`). -/
private def dupSlot {n : Nat} (u v : Fin n) : Nat :=
  if u.val < v.val then u.val + 1 else u.val

/-- Source point in `σ` corresponding to slot `i : Fin n` in `delDup σ u v`. -/
private def srcIdx {n : Nat} (u v i : Fin n) : Fin n :=
  if h : u.val < v.val then
    if i.val ≤ u.val then i
    else if i.val = u.val + 1 then u
    else if i.val ≤ v.val then ⟨i.val - 1, by omega⟩
    else i
  else
    if i.val < v.val then i
    else if hi2 : i.val < u.val then ⟨i.val + 1, by have := u.isLt; omega⟩
    else if i.val = u.val then u
    else i

/-- Embedding 1: maps every `x ≠ v` to its original (non-dup) slot in `delDup σ u v`. -/
private def emb1 {n : Nat} (u v x : Fin n) : Fin n :=
  if h : u.val < v.val then
    if x.val ≤ u.val then x
    else if hx2 : x.val < v.val then ⟨x.val + 1, by have := v.isLt; omega⟩
    else x
  else
    if x.val < v.val then x
    else if x.val ≤ u.val then ⟨x.val - 1, by omega⟩
    else x

/-- Embedding 2: maps `u` to the duplicate slot and every `x ∉ {u, v}` to `emb1 u v x`. -/
private def emb2 {n : Nat} (u v x : Fin n) (huv : u ≠ v) : Fin n :=
  if x = u then ⟨dupSlot u v, by unfold dupSlot; have := u.isLt; have := v.isLt; split <;> omega⟩
  else emb1 u v x

private def delDupVal {n : Nat} (σ : Perm n) (u v i : Fin n) : Nat :=
  2 * (σ.val (srcIdx u v i)).val + (if i.val = dupSlot u v then 1 else 0)

private theorem delDupVal_inj {n : Nat} (σ : Perm n) (u v : Fin n) (huv : u ≠ v) :
    ∀ i j : Fin n, delDupVal σ u v i = delDupVal σ u v j → i = j := by
  intro i j heq
  unfold delDupVal at heq
  have hne_uv : u.val ≠ v.val := fun h => huv (Fin.ext h)
  by_cases hi : i.val = dupSlot u v <;> by_cases hj : j.val = dupSlot u v
  · exact Fin.ext (by omega)
  · simp [hi, hj] at heq; omega
  · simp [hi, hj] at heq; omega
  · simp only [hi, hj, ↓reduceIte, Nat.add_zero] at heq
    have hsrc : srcIdx u v i = srcIdx u v j := σ.inj _ _ (Fin.ext (by omega))
    have hval := congrArg Fin.val hsrc
    unfold srcIdx at hval; unfold dupSlot at hi hj
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hval hi hj
      by_cases i1 : i.val ≤ u.val <;> by_cases i2 : i.val ≤ v.val <;>
      by_cases j1 : j.val ≤ u.val <;> by_cases j2 : j.val ≤ v.val <;>
        (simp only [i1, i2, j1, j2, hi, hj, ↓reduceIte] at hval; exact Fin.ext (by omega))
    · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hval hi hj
      by_cases i1 : i.val < v.val <;> by_cases i2 : i.val < u.val <;>
      by_cases j1 : j.val < v.val <;> by_cases j2 : j.val < u.val <;>
        (simp only [i1, i2, j1, j2, hi, hj, ↓reduceIte, ↓reduceDIte] at hval; exact Fin.ext (by omega))

/-- Permutation obtained by deleting `v` and duplicating `u` in `σ : Perm n`. -/
def delDup {n : Nat} (σ : Perm n) (u v : Fin n) (huv : u ≠ v) : Perm n :=
  standardizeInj (delDupVal σ u v) (delDupVal_inj σ u v huv)

/-- Number of `2413` 4-tuples containing both `u` and `v` is at most `6 * n^2`. -/
private theorem count_both_le {n : Nat} (σ : Perm n) (u v : Fin n) (huv : u ≠ v) :
    (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧ (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
         i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val
      then 1 else 0) ≤ 6 * n ^ 2 := by
  -- For `i0 < i1 < i2 < i3`, let `a = min(u, v)` and `b = max(u, v)`.
  -- Then `(a, b)` occupies one of the 6 ordered pairs of positions among `(i0, i1, i2, i3)`.
  let a := if u.val < v.val then u else v
  let b := if u.val < v.val then v else u
  have hab : a.val < b.val := by
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    dsimp [a, b]; split <;> omega
  have hpt : ∀ i0 i1 i2 i3 : Fin n,
      (if (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧ (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
          i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val
       then 1 else 0) ≤
      (if i0 = a ∧ i1 = b then 1 else 0) + (if i0 = a ∧ i2 = b then 1 else 0) +
      (if i0 = a ∧ i3 = b then 1 else 0) + (if i1 = a ∧ i2 = b then 1 else 0) +
      (if i1 = a ∧ i3 = b then 1 else 0) + (if i2 = a ∧ i3 = b then 1 else 0) := by
    intro i0 i1 i2 i3
    by_cases hc : (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧ (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
                  i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val
    · rw [if_pos hc]
      have ha_mem : i0 = a ∨ i1 = a ∨ i2 = a ∨ i3 = a := by
        dsimp [a]; split; exact hc.1; exact hc.2.1
      have hb_mem : i0 = b ∨ i1 = b ∨ i2 = b ∨ i3 = b := by
        dsimp [b]; split; exact hc.2.1; exact hc.1
      have h01 := hc.2.2.1; have h12 := hc.2.2.2.1; have h23 := hc.2.2.2.2
      cases ha_mem with
      | inl ha0 =>
        cases hb_mem with
        | inl hb0 => rw [← ha0, ← hb0] at hab; omega
        | inr hb123 => cases hb123 with
          | inl hb1 => rw [ha0, hb1]; simp only [and_self, ↓reduceIte]; omega
          | inr hb23 => cases hb23 with
            | inl hb2 => rw [ha0, hb2]; simp only [and_self, ↓reduceIte]; omega
            | inr hb3 => rw [ha0, hb3]; simp only [and_self, ↓reduceIte]; omega
      | inr ha123 => cases ha123 with
        | inl ha1 =>
          cases hb_mem with
          | inl hb0 => rw [← ha1, ← hb0] at hab; omega
          | inr hb123 => cases hb123 with
            | inl hb1 => rw [← ha1, ← hb1] at hab; omega
            | inr hb23 => cases hb23 with
              | inl hb2 => rw [ha1, hb2]; simp only [and_self, ↓reduceIte]; omega
              | inr hb3 => rw [ha1, hb3]; simp only [and_self, ↓reduceIte]; omega
        | inr ha23 => cases ha23 with
          | inl ha2 =>
            cases hb_mem with
            | inl hb0 => rw [← ha2, ← hb0] at hab; omega
            | inr hb123 => cases hb123 with
              | inl hb1 => rw [← ha2, ← hb1] at hab; omega
              | inr hb23 => cases hb23 with
                | inl hb2 => rw [← ha2, ← hb2] at hab; omega
                | inr hb3 => rw [ha2, hb3]; simp only [and_self, ↓reduceIte]; omega
          | inr ha3 =>
            cases hb_mem with
            | inl hb0 => rw [← ha3, ← hb0] at hab; omega
            | inr hb123 => cases hb123 with
              | inl hb1 => rw [← ha3, ← hb1] at hab; omega
              | inr hb23 => cases hb23 with
                | inl hb2 => rw [← ha3, ← hb2] at hab; omega
                | inr hb3 => rw [← ha3, ← hb3] at hab; omega
    · rw [if_neg hc]; omega
  -- Sum each of the 6 indicators = n^2!
  have hs6 : ∀ (f : Fin n → Fin n → Fin n → Fin n → Nat),
      (∀ i0 i1 i2 i3, f i0 i1 i2 i3 = if i0 = a ∧ i1 = b then 1 else 0) →
      (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 => f i0 i1 i2 i3) = n ^ 2 := by
    intro f hf
    have hc : ∀ i0 i1 : Fin n,
        (sumNat n fun i2 => sumNat n fun i3 => f i0 i1 i2 i3) =
        if i0 = a ∧ i1 = b then n * n else 0 := by
      intro i0 i1
      by_cases h : i0 = a ∧ i1 = b
      · rw [if_pos h]
        have : ∀ i2 i3, f i0 i1 i2 i3 = 1 := fun i2 i3 => by rw [hf, if_pos h]
        simp only [this, sumNat_const, Nat.mul_one]
      · rw [if_neg h]
        have : ∀ i2 i3, f i0 i1 i2 i3 = 0 := fun i2 i3 => by rw [hf, if_neg h]
        simp only [this, sumNat_zero]
    simp only [hc]
    have hsplit : ∀ i0 : Fin n, (sumNat n fun i1 => if i0 = a ∧ i1 = b then n * n else 0) =
                  if i0 = a then n * n else 0 := by
      intro i0; by_cases h : i0 = a
      · rw [if_pos h]; simp only [h, true_and, sumNat_single]
      · rw [if_neg h]; simp only [h, false_and, ↓reduceIte, sumNat_zero]
    rw [sumNat_congr hsplit, sumNat_single]
    simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  -- Evaluate the 6 sums directly
  have hbound := sumNat_le fun i0 => sumNat_le fun i1 => sumNat_le fun i2 => sumNat_le fun i3 => hpt i0 i1 i2 i3
  simp only [sumNat_add] at hbound
  -- Each of the 6 sums equals `n ^ 2` by swapping the two fixed variables to the front!
  have h1 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i0 = a ∧ i1 = b then 1 else 0) = n ^ 2 := hs6 _ (fun _ _ _ _ => rfl)
  have h2 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i0 = a ∧ i2 = b then 1 else 0) = n ^ 2 := by
    have : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if i0 = a ∧ i2 = b then 1 else 0) =
      (sumNat n fun i0 => sumNat n fun i2 => sumNat n fun i1 => sumNat n fun i3 =>
        if i0 = a ∧ i2 = b then 1 else 0) := by apply sumNat_congr; intro i0; rw [sumNat_swap]
    rw [this]; exact hs6 _ (fun _ _ _ _ => rfl)
  have h3 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i0 = a ∧ i3 = b then 1 else 0) = n ^ 2 := by
    have : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if i0 = a ∧ i3 = b then 1 else 0) =
      (sumNat n fun i0 => sumNat n fun i3 => sumNat n fun i1 => sumNat n fun i2 =>
        if i0 = a ∧ i3 = b then 1 else 0) := by
      apply sumNat_congr; intro i0
      have s1 : ∀ i1 : Fin n, (sumNat n fun i2 => sumNat n fun i3 => if i0 = a ∧ i3 = b then 1 else 0) =
                              (sumNat n fun i3 => sumNat n fun i2 => if i0 = a ∧ i3 = b then 1 else 0) :=
        fun _ => sumNat_swap _
      rw [sumNat_congr s1, sumNat_swap]
    rw [this]; exact hs6 _ (fun _ _ _ _ => rfl)
  have h4 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i1 = a ∧ i2 = b then 1 else 0) = n ^ 2 := by
    have : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if i1 = a ∧ i2 = b then 1 else 0) =
      (sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i0 => sumNat n fun i3 =>
        if i1 = a ∧ i2 = b then 1 else 0) := by
      rw [sumNat_swap]; apply sumNat_congr; intro i1; rw [sumNat_swap]
    rw [this]; exact hs6 _ (fun _ _ _ _ => rfl)
  have h5 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i1 = a ∧ i3 = b then 1 else 0) = n ^ 2 := by
    have : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if i1 = a ∧ i3 = b then 1 else 0) =
      (sumNat n fun i1 => sumNat n fun i3 => sumNat n fun i0 => sumNat n fun i2 =>
        if i1 = a ∧ i3 = b then 1 else 0) := by
      rw [sumNat_swap]; apply sumNat_congr; intro i1
      have s1 : ∀ i0 : Fin n, (sumNat n fun i2 => sumNat n fun i3 => if i1 = a ∧ i3 = b then 1 else 0) =
                              (sumNat n fun i3 => sumNat n fun i2 => if i1 = a ∧ i3 = b then 1 else 0) :=
        fun _ => sumNat_swap _
      rw [sumNat_congr s1, sumNat_swap]
    rw [this]; exact hs6 _ (fun _ _ _ _ => rfl)
  have h6 : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      if i2 = a ∧ i3 = b then 1 else 0) = n ^ 2 := by
    have : (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if i2 = a ∧ i3 = b then 1 else 0) =
      (sumNat n fun i2 => sumNat n fun i3 => sumNat n fun i0 => sumNat n fun i1 =>
        if i2 = a ∧ i3 = b then 1 else 0) := by
      have s0 : ∀ i0 : Fin n, (sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 => if i2 = a ∧ i3 = b then 1 else 0) =
                              (sumNat n fun i2 => sumNat n fun i1 => sumNat n fun i3 => if i2 = a ∧ i3 = b then 1 else 0) :=
        fun _ => sumNat_swap _
      rw [sumNat_congr s0, sumNat_swap]; apply sumNat_congr; intro i2
      have s1 : ∀ i0 : Fin n, (sumNat n fun i1 => sumNat n fun i3 => if i2 = a ∧ i3 = b then 1 else 0) =
                              (sumNat n fun i3 => sumNat n fun i1 => if i2 = a ∧ i3 = b then 1 else 0) :=
        fun _ => sumNat_swap _
      rw [sumNat_congr s1, sumNat_swap]
    rw [this]; exact hs6 _ (fun _ _ _ _ => rfl)
  omega

/-- **Finite Delete-and-Duplicate Lower Bound**:
    `count2413 (delDup σ u v) + deg2413 σ v + 6 * n^2 ≥ count2413 σ + deg2413 σ u`. -/
theorem count2413_delDup_ge {n : Nat} (σ : Perm n) (u v : Fin n) (huv : u ≠ v) :
    count2413 σ + deg2413 σ u ≤ count2413 (delDup σ u v huv) + deg2413 σ v + 6 * n ^ 2 := by
  let τ := delDup σ u v huv
  let ds := dupSlot u v
  have hne_uv : u.val ≠ v.val := fun h => huv (Fin.ext h)
  -- Key properties of `emb1` and `emb2` on `{x | x ≠ v}`:
  have hemb1_ne_ds : ∀ x : Fin n, x ≠ v → (emb1 u v x).val ≠ ds := by
    intro x hxv; have hne : x.val ≠ v.val := fun h => hxv (Fin.ext h)
    unfold emb1 ds dupSlot
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases h1 : x.val ≤ u.val
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : x.val < v.val <;> (simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; omega)
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases h1 : x.val < v.val
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : x.val ≤ u.val <;> (simp only [h1, h2, ↓reduceIte]; omega)
  have hemb1_src : ∀ x : Fin n, x ≠ v → srcIdx u v (emb1 u v x) = x := by
    intro x hxv; have hne : x.val ≠ v.val := fun h => hxv (Fin.ext h)
    apply Fin.ext; unfold srcIdx emb1
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceDIte]
      by_cases h1 : x.val ≤ u.val
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : x.val < v.val
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, show ¬(x.val + 1 ≤ u.val) by omega,
                     show ¬(x.val + 1 = u.val + 1) by omega, show x.val + 1 ≤ v.val by omega]; omega
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, show ¬(x.val = u.val + 1) by omega, show ¬(x.val ≤ v.val) by omega]
    · simp only [hlt, ↓reduceDIte]
      by_cases h1 : x.val < v.val
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : x.val ≤ u.val
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, show ¬(x.val - 1 < v.val) by omega, show x.val - 1 < u.val by omega]; omega
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, show ¬(x.val < u.val) by omega, show ¬(x.val = u.val) by omega]
  have hemb1_lt : ∀ x y : Fin n, x ≠ v → y ≠ v → x.val < y.val → (emb1 u v x).val < (emb1 u v y).val := by
    intro x y hxv hyv hxy
    have hxne : x.val ≠ v.val := fun h => hxv (Fin.ext h)
    have hyne : y.val ≠ v.val := fun h => hyv (Fin.ext h)
    unfold emb1; by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceDIte]
      by_cases x1 : x.val ≤ u.val <;> by_cases x2 : x.val < v.val <;>
      by_cases y1 : y.val ≤ u.val <;> by_cases y2 : y.val < v.val <;>
        (simp only [x1, x2, y1, y2, ↓reduceIte, ↓reduceDIte]; omega)
    · simp only [hlt, ↓reduceDIte]
      by_cases x1 : x.val < v.val <;> by_cases x2 : x.val ≤ u.val <;>
      by_cases y1 : y.val < v.val <;> by_cases y2 : y.val ≤ u.val <;>
        (simp only [x1, x2, y1, y2, ↓reduceIte]; omega)
  have hemb2_lt : ∀ x y : Fin n, x ≠ v → y ≠ v → x.val < y.val →
      (emb2 u v x huv).val < (emb2 u v y huv).val := by
    intro x y hxv hyv hxy
    have hxne : x.val ≠ v.val := fun h => hxv (Fin.ext h)
    have hyne : y.val ≠ v.val := fun h => hyv (Fin.ext h)
    unfold emb2 dupSlot emb1
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · rw [hxu, hyu] at hxy; omega
    · subst x
      have hyu' : y.val ≠ u.val := fun h => hyu (Fin.ext h)
      simp only [↓reduceIte, hyu]
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        by_cases y1 : y.val ≤ u.val <;> by_cases y2 : y.val < v.val <;> (simp only [y1, y2, ↓reduceIte, ↓reduceDIte]; omega)
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        by_cases y1 : y.val < v.val <;> by_cases y2 : y.val ≤ u.val <;> (simp only [y1, y2, ↓reduceIte]; omega)
    · subst y
      have hxu' : x.val ≠ u.val := fun h => hxu (Fin.ext h)
      simp only [↓reduceIte, hxu]
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        by_cases x1 : x.val ≤ u.val <;> by_cases x2 : x.val < v.val <;> (simp only [x1, x2, ↓reduceIte, ↓reduceDIte]; omega)
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        by_cases x1 : x.val < v.val <;> by_cases x2 : x.val ≤ u.val <;> (simp only [x1, x2, ↓reduceIte]; omega)
    · simp only [hxu, hyu, ↓reduceIte]
      exact hemb1_lt x y hxv hyv hxy
  have hval1 : ∀ x : Fin n, x ≠ v → delDupVal σ u v (emb1 u v x) = 2 * (σ.val x).val := by
    intro x hxv; unfold delDupVal
    rw [hemb1_src x hxv, if_neg (hemb1_ne_ds x hxv)]; omega
  have hval2_u : delDupVal σ u v (emb2 u v u huv) = 2 * (σ.val u).val + 1 := by
    unfold delDupVal emb2
    simp only [↓reduceIte]
    have hsrc_ds : srcIdx u v ⟨dupSlot u v, by unfold dupSlot; have := u.isLt; have := v.isLt; split <;> omega⟩ = u := by
      apply Fin.ext; unfold srcIdx dupSlot
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte, show ¬(u.val + 1 ≤ u.val) by omega]
      · simp only [hlt, ↓reduceDIte, ↓reduceIte, show ¬(u.val < v.val) by omega, show ¬(u.val < u.val) by omega]
    rw [hsrc_ds]
  have hval_lt2 : ∀ x y : Fin n, x ≠ v → y ≠ v → x ≠ y →
      ((τ.val (emb2 u v x huv)).val < (τ.val (emb2 u v y huv)).val ↔ (σ.val x).val < (σ.val y).val) := by
    intro x y hxv hyv hxy
    have hne_s : (σ.val x).val ≠ (σ.val y).val := fun h => hxy (σ.inj x y (Fin.ext h))
    dsimp [τ, delDup]
    rw [standardizeInj_lt_iff]
    by_cases hxu : x = u
    · subst x
      have hyu : y ≠ u := Ne.symm hxy
      have h2y : emb2 u v y huv = emb1 u v y := by unfold emb2; simp [hyu]
      rw [hval2_u, h2y, hval1 y hyv]; omega
    · by_cases hyu : y = u
      · subst y
        have h2x : emb2 u v x huv = emb1 u v x := by unfold emb2; simp [hxu]
        rw [h2x, hval1 x hxv, hval2_u]; omega
      · have h2x : emb2 u v x huv = emb1 u v x := by unfold emb2; simp [hxu]
        have h2y : emb2 u v y huv = emb1 u v y := by unfold emb2; simp [hyu]
        rw [h2x, h2y, hval1 x hxv, hval1 y hyv]; omega
  have hval_lt1 : ∀ x y : Fin n, x ≠ v → y ≠ v →
      ((τ.val (emb1 u v x)).val < (τ.val (emb1 u v y)).val ↔ (σ.val x).val < (σ.val y).val) := by
    intro x y hxv hyv
    dsimp [τ, delDup]
    rw [standardizeInj_lt_iff, hval1 x hxv, hval1 y hyv]; omega
  -- Split `count2413 τ` into `part1` (none of j0..j3 is `ds`) + `part2` (at least one of j0..j3 is `ds`)!
  let part1 := sumNat n fun j0 => sumNat n fun j1 => sumNat n fun j2 => sumNat n fun j3 =>
    if j0.val ≠ ds ∧ j1.val ≠ ds ∧ j2.val ≠ ds ∧ j3.val ≠ ds ∧
       j0.val < j1.val ∧ j1.val < j2.val ∧ j2.val < j3.val ∧
       is2413 (τ.val j0).val (τ.val j1).val (τ.val j2).val (τ.val j3).val = true
    then 1 else 0
  let part2 := sumNat n fun j0 => sumNat n fun j1 => sumNat n fun j2 => sumNat n fun j3 =>
    if (j0.val = ds ∨ j1.val = ds ∨ j2.val = ds ∨ j3.val = ds) ∧
       j0.val < j1.val ∧ j1.val < j2.val ∧ j2.val < j3.val ∧
       is2413 (τ.val j0).val (τ.val j1).val (τ.val j2).val (τ.val j3).val = true
    then 1 else 0
  have hsplit_τ : part1 + part2 = count2413 τ := by
    dsimp [part1, part2, count2413]
    simp only [← sumNat_add]
    apply sumNat_congr; intro j0; apply sumNat_congr; intro j1
    apply sumNat_congr; intro j2; apply sumNat_congr; intro j3
    by_cases hd : j0.val = ds ∨ j1.val = ds ∨ j2.val = ds ∨ j3.val = ds
    · have hnd : ¬ (j0.val ≠ ds ∧ j1.val ≠ ds ∧ j2.val ≠ ds ∧ j3.val ≠ ds) := by
        intro hc; cases hd with | inl h => exact hc.1 h | inr hd => cases hd with
        | inl h => exact hc.2.1 h | inr hd => cases hd with | inl h => exact hc.2.2.1 h | inr h => exact hc.2.2.2 h
      by_cases hc : j0.val < j1.val ∧ j1.val < j2.val ∧ j2.val < j3.val ∧
                    is2413 (τ.val j0).val (τ.val j1).val (τ.val j2).val (τ.val j3).val = true
      · rw [if_neg (fun h => hnd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩), if_pos ⟨hd, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2.2.2.2), if_neg (fun h => hc h.2), if_neg hc]
    · have hnd : j0.val ≠ ds ∧ j1.val ≠ ds ∧ j2.val ≠ ds ∧ j3.val ≠ ds :=
        ⟨fun h => hd (Or.inl h), fun h => hd (Or.inr (Or.inl h)),
         fun h => hd (Or.inr (Or.inr (Or.inl h))), fun h => hd (Or.inr (Or.inr (Or.inr h)))⟩
      by_cases hc : j0.val < j1.val ∧ j1.val < j2.val ∧ j2.val < j3.val ∧
                    is2413 (τ.val j0).val (τ.val j1).val (τ.val j2).val (τ.val j3).val = true
      · rw [if_pos ⟨hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2, hc⟩, if_neg (fun h => hd h.1), if_pos hc]
      · rw [if_neg (fun h => hc h.2.2.2.2), if_neg (fun h => hc h.2), if_neg hc]
  -- Bijection `b1 : Fin n → Fin n` extending `emb1` (mapping `v ↦ ds` and `x ≠ v ↦ emb1 x`)!
  let dsFin : Fin n := ⟨ds, by unfold ds dupSlot; have := u.isLt; have := v.isLt; split <;> omega⟩
  let b1 : Fin n → Fin n := fun x => if x = v then dsFin else emb1 u v x
  let b1Inv : Fin n → Fin n := fun j => if j.val = ds then v else srcIdx u v j
  have hb1_1 : ∀ x, b1Inv (b1 x) = x := by
    intro x; dsimp [b1, b1Inv]
    by_cases hxv : x = v
    · subst hxv; simp [dsFin]
    · simp only [hxv, ↓reduceIte, hemb1_ne_ds x hxv, hemb1_src x hxv]
  have hb1_2 : ∀ j, b1 (b1Inv j) = j := by
    intro j; dsimp [b1, b1Inv]
    by_cases hj : j.val = ds
    · simp only [hj, ↓reduceIte]; exact Fin.ext hj.symm
    · have hsrc_ne_v : srcIdx u v j ≠ v := by
        intro heq; have hv := congrArg Fin.val heq
        unfold srcIdx at hv; unfold ds dupSlot at hj
        by_cases hlt : u.val < v.val
        · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hv hj
          by_cases j1 : j.val ≤ u.val
          · simp only [j1, ↓reduceIte] at hv; omega
          · by_cases j2 : j.val ≤ v.val <;> (simp only [j1, j2, hj, ↓reduceIte] at hv; omega)
        · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hv hj
          by_cases j1 : j.val < v.val
          · simp only [j1, ↓reduceIte] at hv; omega
          · by_cases j2 : j.val < u.val <;> (simp only [j1, j2, hj, ↓reduceIte, ↓reduceDIte] at hv; omega)
      simp only [hj, hsrc_ne_v, ↓reduceIte]
      apply Fin.ext; unfold ds dupSlot at hj; unfold emb1 srcIdx
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hj ⊢
        by_cases j1 : j.val ≤ u.val
        · simp only [j1, ↓reduceIte]
        · by_cases j2 : j.val ≤ v.val
          · simp only [j1, j2, hj, ↓reduceIte, ↓reduceDIte, show ¬(j.val - 1 ≤ u.val) by omega, show j.val - 1 < v.val by omega]; omega
          · simp only [j1, j2, hj, ↓reduceIte, ↓reduceDIte, show ¬(j.val < v.val) by omega]
      · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hj ⊢
        by_cases j1 : j.val < v.val
        · simp only [j1, ↓reduceIte]
        · by_cases j2 : j.val < u.val
          · simp only [j1, j2, hj, ↓reduceIte, ↓reduceDIte, show ¬(j.val + 1 < v.val) by omega, show j.val + 1 ≤ u.val by omega]; omega
          · simp only [j1, j2, hj, ↓reduceIte, ↓reduceDIte, show ¬(j.val ≤ u.val) by omega]
  -- Bound 1: `count2413 σ ≤ part1 + deg2413 σ v` (via bijection `b1`)!
  have hpart1 : count2413 σ ≤ part1 + deg2413 σ v := by
    have hp1_eq : part1 = sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if (b1 i0).val ≠ ds ∧ (b1 i1).val ≠ ds ∧ (b1 i2).val ≠ ds ∧ (b1 i3).val ≠ ds ∧
           (b1 i0).val < (b1 i1).val ∧ (b1 i1).val < (b1 i2).val ∧ (b1 i2).val < (b1 i3).val ∧
           is2413 (τ.val (b1 i0)).val (τ.val (b1 i1)).val (τ.val (b1 i2)).val (τ.val (b1 i3)).val = true
        then 1 else 0 := by
      dsimp [part1]
      rw [← sumNat_bij b1 b1Inv hb1_1 hb1_2]; apply sumNat_congr; intro i0
      rw [← sumNat_bij b1 b1Inv hb1_1 hb1_2]; apply sumNat_congr; intro i1
      rw [← sumNat_bij b1 b1Inv hb1_1 hb1_2]; apply sumNat_congr; intro i2
      rw [← sumNat_bij b1 b1Inv hb1_1 hb1_2]
    rw [hp1_eq]; unfold count2413 deg2413
    simp only [← sumNat_add]
    apply sumNat_le; intro i0; apply sumNat_le; intro i1
    apply sumNat_le; intro i2; apply sumNat_le; intro i3
    by_cases hc : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                  is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    · rw [if_pos hc]
      by_cases hv : i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v
      · have hdeg1 : (if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
            i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then 1 else 0) = 1 :=
          if_pos ⟨hv, hc⟩
        rw [hdeg1]; omega
      · have h0 : i0 ≠ v := fun h => hv (Or.inl h)
        have h1 : i1 ≠ v := fun h => hv (Or.inr (Or.inl h))
        have h2 : i2 ≠ v := fun h => hv (Or.inr (Or.inr (Or.inl h)))
        have h3 : i3 ≠ v := fun h => hv (Or.inr (Or.inr (Or.inr h)))
        have hb0 : b1 i0 = emb1 u v i0 := by dsimp [b1]; simp [h0]
        have hb1 : b1 i1 = emb1 u v i1 := by dsimp [b1]; simp [h1]
        have hb2 : b1 i2 = emb1 u v i2 := by dsimp [b1]; simp [h2]
        have hb3 : b1 i3 = emb1 u v i3 := by dsimp [b1]; simp [h3]
        have his : is2413 (τ.val (emb1 u v i0)).val (τ.val (emb1 u v i1)).val
                          (τ.val (emb1 u v i2)).val (τ.val (emb1 u v i3)).val = true := by
          rw [is2413_of_lt_iff (hval_lt1 i2 i0 h2 h0) (hval_lt1 i0 i3 h0 h3) (hval_lt1 i3 i1 h3 h1)]
          exact hc.2.2.2
        rw [hb0, hb1, hb2, hb3, if_pos ⟨hemb1_ne_ds i0 h0, hemb1_ne_ds i1 h1, hemb1_ne_ds i2 h2, hemb1_ne_ds i3 h3,
                                         hemb1_lt i0 i1 h0 h1 hc.1, hemb1_lt i1 i2 h1 h2 hc.2.1,
                                         hemb1_lt i2 i3 h2 h3 hc.2.2.1, his⟩]
        omega
    · rw [if_neg hc]; omega
  -- Bijection `b2 : Fin n → Fin n` extending `emb2` (mapping `v ↦ emb1 u v u`, `u ↦ dsFin`, `x ∉ {u,v} ↦ emb1 u v x`)!
  let b2 : Fin n → Fin n := fun x => if x = v then emb1 u v u else emb2 u v x huv
  let b2Inv : Fin n → Fin n := fun j =>
    if j.val = ds then u else if j = emb1 u v u then v else srcIdx u v j
  have hb2_1 : ∀ x, b2Inv (b2 x) = x := by
    intro x; dsimp [b2, b2Inv]
    by_cases hxv : x = v
    · subst hxv; simp [hemb1_ne_ds u huv]
    · by_cases hxu : x = u
      · subst hxu; unfold emb2; simp [huv, ds]
      · have h2x : emb2 u v x huv = emb1 u v x := by unfold emb2; simp [hxu]
        rw [if_neg hxv, h2x, if_neg (hemb1_ne_ds x hxv)]
        have hne_eu : emb1 u v x ≠ emb1 u v u := fun heq => by
          have := congrArg (srcIdx u v) heq
          rw [hemb1_src x hxv, hemb1_src u huv] at this; exact hxu this
        rw [if_neg hne_eu, hemb1_src x hxv]
  have hb2_2 : ∀ j, b2 (b2Inv j) = j := by
    intro j; dsimp [b2, b2Inv]
    by_cases hj : j.val = ds
    · simp only [hj, ↓reduceIte, huv]; unfold emb2; simp only [↓reduceIte]; exact Fin.ext hj.symm
    · by_cases hju : j = emb1 u v u
      · subst hju; simp [hemb1_ne_ds u huv]
      · rw [if_neg hj, if_neg hju]
        have hs_eq : b1Inv j = srcIdx u v j := by dsimp [b1Inv]; simp [hj]
        have hs_ne_v : srcIdx u v j ≠ v := by
          intro h; have h2 := hb1_2 j; rw [hs_eq, h] at h2; dsimp [b1] at h2
          simp only [↓reduceIte] at h2; exact hj (congrArg Fin.val h2).symm
        have hs_ne_u : srcIdx u v j ≠ u := by
          intro h; have h2 := hb1_2 j; rw [hs_eq, h] at h2; dsimp [b1] at h2
          simp only [huv, ↓reduceIte] at h2; exact hju h2.symm
        rw [if_neg hs_ne_v]; unfold emb2; rw [if_neg hs_ne_u]
        have h2 := hb1_2 j; rw [hs_eq] at h2; dsimp [b1] at h2; rw [if_neg hs_ne_v] at h2; exact h2
  -- Bound 2: `deg2413 σ u ≤ part2 + 6 * n^2` (via bijection `b2`)!
  have hpart2 : deg2413 σ u ≤ part2 + 6 * n ^ 2 := by
    have hboth := count_both_le σ u v huv
    have hp2_eq : part2 = sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if ((b2 i0).val = ds ∨ (b2 i1).val = ds ∨ (b2 i2).val = ds ∨ (b2 i3).val = ds) ∧
           (b2 i0).val < (b2 i1).val ∧ (b2 i1).val < (b2 i2).val ∧ (b2 i2).val < (b2 i3).val ∧
           is2413 (τ.val (b2 i0)).val (τ.val (b2 i1)).val (τ.val (b2 i2)).val (τ.val (b2 i3)).val = true
        then 1 else 0 := by
      dsimp [part2]
      rw [← sumNat_bij b2 b2Inv hb2_1 hb2_2]; apply sumNat_congr; intro i0
      rw [← sumNat_bij b2 b2Inv hb2_1 hb2_2]; apply sumNat_congr; intro i1
      rw [← sumNat_bij b2 b2Inv hb2_1 hb2_2]; apply sumNat_congr; intro i2
      rw [← sumNat_bij b2 b2Inv hb2_1 hb2_2]
    suffices deg2413 σ u ≤ part2 +
        (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
          if (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧ (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
             i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) by omega
    rw [hp2_eq]; unfold deg2413
    simp only [← sumNat_add]
    apply sumNat_le; intro i0; apply sumNat_le; intro i1
    apply sumNat_le; intro i2; apply sumNat_le; intro i3
    by_cases hc : (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧
                  i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                  is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    · rw [if_pos hc]
      by_cases hv : i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v
      · have hboth1 : (if (i0 = u ∨ i1 = u ∨ i2 = u ∨ i3 = u) ∧ (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
            i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) = 1 :=
          if_pos ⟨hc.1, hv, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
        rw [hboth1]; omega
      · have h0 : i0 ≠ v := fun h => hv (Or.inl h)
        have h1 : i1 ≠ v := fun h => hv (Or.inr (Or.inl h))
        have h2 : i2 ≠ v := fun h => hv (Or.inr (Or.inr (Or.inl h)))
        have h3 : i3 ≠ v := fun h => hv (Or.inr (Or.inr (Or.inr h)))
        have hb0 : b2 i0 = emb2 u v i0 huv := by dsimp [b2]; simp [h0]
        have hb1 : b2 i1 = emb2 u v i1 huv := by dsimp [b2]; simp [h1]
        have hb2 : b2 i2 = emb2 u v i2 huv := by dsimp [b2]; simp [h2]
        have hb3 : b2 i3 = emb2 u v i3 huv := by dsimp [b2]; simp [h3]
        have hds_hit : (emb2 u v i0 huv).val = ds ∨ (emb2 u v i1 huv).val = ds ∨
                       (emb2 u v i2 huv).val = ds ∨ (emb2 u v i3 huv).val = ds := by
          have hu_ds : (emb2 u v u huv).val = ds := by unfold emb2 ds; simp
          cases hc.1 with
          | inl h => rw [h]; exact Or.inl hu_ds
          | inr h => cases h with
            | inl h => rw [h]; exact Or.inr (Or.inl hu_ds)
            | inr h => cases h with
              | inl h => rw [h]; exact Or.inr (Or.inr (Or.inl hu_ds))
              | inr h => rw [h]; exact Or.inr (Or.inr (Or.inr hu_ds))
        have hne20 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; omega
        have hne03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
        have hne31 : i3 ≠ i1 := fun h => by have := congrArg Fin.val h; omega
        have his : is2413 (τ.val (emb2 u v i0 huv)).val (τ.val (emb2 u v i1 huv)).val
                          (τ.val (emb2 u v i2 huv)).val (τ.val (emb2 u v i3 huv)).val = true := by
          rw [is2413_of_lt_iff (hval_lt2 i2 i0 h2 h0 hne20) (hval_lt2 i0 i3 h0 h3 hne03) (hval_lt2 i3 i1 h3 h1 hne31)]
          exact hc.2.2.2.2
        rw [hb0, hb1, hb2, hb3, if_pos ⟨hds_hit, hemb2_lt i0 i1 h0 h1 hc.2.1,
                                         hemb2_lt i1 i2 h1 h2 hc.2.2.1, hemb2_lt i2 i3 h2 h3 hc.2.2.2.1, his⟩]
        omega
    · rw [if_neg hc]; omega
  dsimp [τ] at hsplit_τ
  omega

/-- **Pointwise Degree Stationarity for Any Maximizer**:
    If `σ : Perm n` maximizes `count2413`, then `∀ u v, deg2413 σ u ≤ deg2413 σ v + 6 * n^2`. -/
theorem deg2413_diff_le {n : Nat} (σ : Perm n) (hmax : ∀ σ' : Perm n, count2413 σ' ≤ count2413 σ)
    (u v : Fin n) : deg2413 σ u ≤ deg2413 σ v + 6 * n ^ 2 := by
  by_cases huv : u = v
  · subst huv; omega
  · have h1 := count2413_delDup_ge σ u v huv
    have h2 := hmax (delDup σ u v huv)
    omega

/-- **Exact Integer Degree-Balance Bound for Any Maximizer**:
    `|n * deg2413 σ v - 4 * count2413 σ| ≤ 6 * n^3`. -/
theorem deg2413_balance {n : Nat} (σ : Perm n) (hmax : ∀ σ' : Perm n, count2413 σ' ≤ count2413 σ)
    (v : Fin n) :
    -(6 * (n : Int) ^ 3) ≤ (n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int) ∧
    (n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int) ≤ 6 * (n : Int) ^ 3 := by
  have hsum : (sumInt n fun u => (deg2413 σ u : Int)) = 4 * (count2413 σ : Int) := by
    rw [sumInt_ofNat, sum_deg2413]; omega
  have hdiff : (n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int) =
      sumInt n fun u => (deg2413 σ v : Int) - (deg2413 σ u : Int) := by
    rw [sumInt_sub, sumInt_const, hsum]
  rw [hdiff]
  have hpt : ∀ u : Fin n, -(6 * (n : Int) ^ 2) ≤ (deg2413 σ v : Int) - (deg2413 σ u : Int) ∧
                           (deg2413 σ v : Int) - (deg2413 σ u : Int) ≤ 6 * (n : Int) ^ 2 := by
    intro u
    have h1 := deg2413_diff_le σ hmax u v
    have h2 := deg2413_diff_le σ hmax v u
    have hcast : ((6 * n ^ 2 : Nat) : Int) = 6 * (n : Int) ^ 2 := by
      simp [Int.natCast_mul, Int.natCast_pow]
    omega
  have habs := sumInt_abs_le hpt
  have hpow3 : (n : Int) * (6 * (n : Int) ^ 2) = 6 * (n : Int) ^ 3 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.mul_left_comm (n : Int) 6, Int.mul_assoc]
  rw [hpow3] at habs
  exact habs

-- ============================================================================
-- 3. Order-7 Stationarity Sum Bound (`sumInc7_statSingle_bound`)
-- ============================================================================

/-- Insert a point `v` into a strictly increasing 3-tuple `(a0 < a1 < a2)` (with `v ∉ {a0,a1,a2}`),
    returning the sorted 4-tuple `(x0, x1, x2, x3)` and the rank `0..3` of `v`. -/
def insert4 {n : Nat} (v a0 a1 a2 : Fin n) : Fin n × Fin n × Fin n × Fin n × Nat :=
  if v.val < a0.val then (v, a0, a1, a2, 0)
  else if v.val < a1.val then (a0, v, a1, a2, 1)
  else if v.val < a2.val then (a0, a1, v, a2, 2)
  else (a0, a1, a2, v, 3)

/-- 1-rooted `2413` indicator for `(v, a0 < a1 < a2)`. -/
def ind2413At {n : Nat} (σ : Perm n) (v a0 a1 a2 : Fin n) : Int :=
  if a0.val < a1.val ∧ a1.val < a2.val ∧ v ≠ a0 ∧ v ≠ a1 ∧ v ≠ a2 then
    let (x0, x1, x2, x3, _) := insert4 v a0 a1 a2
    if is2413 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val then 1 else 0
  else 0

/-- 1-rooted stationarity weight for `(v, b0 < b1 < b2)`. -/
def statAt {n : Nat} (σ : Perm n) (v b0 b1 b2 : Fin n) : Int :=
  if b0.val < b1.val ∧ b1.val < b2.val ∧ v ≠ b0 ∧ v ≠ b1 ∧ v ≠ b2 then
    let (x0, x1, x2, x3, r) := insert4 v b0 b1 b2
    statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) r
  else 0

/-- `∑_{a0, a1, a2} ind2413At σ v a0 a1 a2 = deg2413 σ v`! -/
private theorem sum_ind2413At_eq_deg {n : Nat} (σ : Perm n) (v : Fin n) :
    (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 => ind2413At σ v a0 a1 a2) =
    (deg2413 σ v : Int) := by
  -- Split `deg2413 σ v` into the 4 disjoint positions `v = i0`, `v = i1`, `v = i2`, `v = i3`!
  unfold deg2413
  rw [← sumInt_ofNat]
  -- Expand LHS by the 4 intervals for `v` relative to `a0 < a1 < a2`:
  have hlhs : (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 => ind2413At σ v a0 a1 a2) =
      (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
        (if v.val < a0.val ∧ a0.val < a1.val ∧ a1.val < a2.val ∧
            is2413 (σ.val v).val (σ.val a0).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) +
        (if a0.val < v.val ∧ v.val < a1.val ∧ a1.val < a2.val ∧
            is2413 (σ.val a0).val (σ.val v).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) +
        (if a0.val < a1.val ∧ a1.val < v.val ∧ v.val < a2.val ∧
            is2413 (σ.val a0).val (σ.val a1).val (σ.val v).val (σ.val a2).val = true then (1 : Int) else 0) +
        (if a0.val < a1.val ∧ a1.val < a2.val ∧ a2.val < v.val ∧
            is2413 (σ.val a0).val (σ.val a1).val (σ.val a2).val (σ.val v).val = true then (1 : Int) else 0)) := by
    apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
    unfold ind2413At insert4
    by_cases hcond : a0.val < a1.val ∧ a1.val < a2.val ∧ v ≠ a0 ∧ v ≠ a1 ∧ v ≠ a2
    · rw [if_pos hcond]
      have h0 : v.val ≠ a0.val := fun h => hcond.2.2.1 (Fin.ext h)
      have h1 : v.val ≠ a1.val := fun h => hcond.2.2.2.1 (Fin.ext h)
      have h2 : v.val ≠ a2.val := fun h => hcond.2.2.2.2 (Fin.ext h)
      have ha01 := hcond.1; have ha12 := hcond.2.1
      by_cases c0 : v.val < a0.val
      · simp [c0, ha01, ha12, show ¬ (a0.val < v.val) by omega, show ¬ (a1.val < v.val) by omega, show ¬ (a2.val < v.val) by omega]
      · by_cases c1 : v.val < a1.val
        · have h0' : a0.val < v.val := by omega
          simp [c0, c1, h0', ha01, ha12, show ¬ (a1.val < v.val) by omega, show ¬ (a2.val < v.val) by omega]
        · by_cases c2 : v.val < a2.val
          · have h1' : a1.val < v.val := by omega
            simp [c0, c1, c2, h1', ha01, ha12, show ¬ (a2.val < v.val) by omega]
          · have h2' : a2.val < v.val := by omega
            simp [c0, c1, c2, h2', ha01, ha12]
    · rw [if_neg hcond]
      have z0 : (if v.val < a0.val ∧ a0.val < a1.val ∧ a1.val < a2.val ∧
          is2413 (σ.val v).val (σ.val a0).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hcond ⟨h.2.1, h.2.2.1, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩)
      have z1 : (if a0.val < v.val ∧ v.val < a1.val ∧ a1.val < a2.val ∧
          is2413 (σ.val a0).val (σ.val v).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hcond ⟨by omega, h.2.2.1, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩)
      have z2 : (if a0.val < a1.val ∧ a1.val < v.val ∧ v.val < a2.val ∧
          is2413 (σ.val a0).val (σ.val a1).val (σ.val v).val (σ.val a2).val = true then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hcond ⟨h.1, by omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩)
      have z3 : (if a0.val < a1.val ∧ a1.val < a2.val ∧ a2.val < v.val ∧
          is2413 (σ.val a0).val (σ.val a1).val (σ.val a2).val (σ.val v).val = true then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hcond ⟨h.1, h.2.1, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩)
      rw [z0, z1, z2, z3]; omega
  -- Split RHS (`deg2413 σ v`) into the exact same 4 sums by substituting `i_k = v` via `sumInt_single`!
  have hrhs : (sumInt n fun i0 => ((sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
        then 1 else 0) : Int)) =
      (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
        (if i0 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) +
        (if i1 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) +
        (if i2 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) +
        (if i3 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0)) := by
    apply sumInt_congr; intro i0; rw [← sumInt_ofNat]
    apply sumInt_congr; intro i1; rw [← sumInt_ofNat]
    apply sumInt_congr; intro i2; rw [← sumInt_ofNat]
    apply sumInt_congr; intro i3
    by_cases hc : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                  is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    · have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; omega
      have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      by_cases e0 : i0 = v
      · subst e0; simp [hc, Ne.symm h01, Ne.symm h02, Ne.symm h03]
      · by_cases e1 : i1 = v
        · subst e1; simp [hc, h01, Ne.symm h12, Ne.symm h13]
        · by_cases e2 : i2 = v
          · subst e2; simp [hc, h02, h12, Ne.symm h23]
          · by_cases e3 : i3 = v
            · subst e3; simp [hc, h03, h13, h23]
            · simp [hc, e0, e1, e2, e3]
    · simp [hc]
  rw [hlhs, hrhs]
  simp only [sumInt_add]
  have hcol : ∀ (F : Fin n → Int), (sumInt n fun i => if i = v then F i else 0) = F v := by
    intro F
    have : (sumInt n fun i => if i = v then F i else 0) = (sumInt n fun i => if i = v then F v else 0) := by
      apply sumInt_congr; intro i; by_cases h : i = v; subst h; simp; simp [h]
    rw [this, sumInt_single]
  -- Match each of the 4 terms by collapsing the `i_k = v` variable!
  have t0 : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
      if i0 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
         is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
      if v.val < a0.val ∧ a0.val < a1.val ∧ a1.val < a2.val ∧
         is2413 (σ.val v).val (σ.val a0).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) := by
    have : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
        if i0 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun i0 => if i0 = v then sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0 else 0) := by
      apply sumInt_congr; intro i0; by_cases h : i0 = v
      · simp [h]
      · simp [h, sumInt_zero]
    rw [this, hcol]
  have t1 : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
      if i1 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
         is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
      if a0.val < v.val ∧ v.val < a1.val ∧ a1.val < a2.val ∧
         is2413 (σ.val a0).val (σ.val v).val (σ.val a1).val (σ.val a2).val = true then (1 : Int) else 0) := by
    apply sumInt_congr; intro a0
    have : (sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
        if i1 = v ∧ a0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun i1 => if i1 = v then sumInt n fun i2 => sumInt n fun i3 =>
        if a0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0 else 0) := by
      apply sumInt_congr; intro i1; by_cases h : i1 = v <;> simp [h, sumInt_zero]
    rw [this, hcol]
  have t2 : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
      if i2 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
         is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
      if a0.val < a1.val ∧ a1.val < v.val ∧ v.val < a2.val ∧
         is2413 (σ.val a0).val (σ.val a1).val (σ.val v).val (σ.val a2).val = true then (1 : Int) else 0) := by
    apply sumInt_congr; intro a0; apply sumInt_congr; intro a1
    have : (sumInt n fun i2 => sumInt n fun i3 =>
        if i2 = v ∧ a0.val < a1.val ∧ a1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val a1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun i2 => if i2 = v then sumInt n fun i3 =>
        if a0.val < a1.val ∧ a1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val a1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0 else 0) := by
      apply sumInt_congr; intro i2; by_cases h : i2 = v <;> simp [h, sumInt_zero]
    rw [this, hcol]
  have t3 : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
      if i3 = v ∧ i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
         is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
      if a0.val < a1.val ∧ a1.val < a2.val ∧ a2.val < v.val ∧
         is2413 (σ.val a0).val (σ.val a1).val (σ.val a2).val (σ.val v).val = true then (1 : Int) else 0) := by
    apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
    have : (sumInt n fun i3 =>
        if i3 = v ∧ a0.val < a1.val ∧ a1.val < a2.val ∧ a2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val a1).val (σ.val a2).val (σ.val i3).val = true then (1 : Int) else 0) =
      (sumInt n fun i3 => if i3 = v then
        if a0.val < a1.val ∧ a1.val < a2.val ∧ a2.val < i3.val ∧
           is2413 (σ.val a0).val (σ.val a1).val (σ.val a2).val (σ.val i3).val = true then (1 : Int) else 0 else 0) := by
      apply sumInt_congr; intro i3; by_cases h : i3 = v <;> simp [h]
    rw [this, hcol]
  rw [t0, t1, t2, t3]

/-- **Zero-Sum Identity**: `∑_v ∑_{b0, b1, b2} statAt σ v b0 b1 b2 = 0` IDENTICALLY for every `σ : Perm n`! -/
private theorem sum_statAt_zero {n : Nat} (σ : Perm n) :
    (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => statAt σ v b0 b1 b2) = 0 := by
  -- Split `statAt` into the 4 intervals `v < b0`, `b0 < v < b1`, `b1 < v < b2`, `b2 < v`,
  -- and re-index each of the 4 sums as a strictly increasing 4-tuple `(x0 < x1 < x2 < x3)`!
  have hlhs : (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => statAt σ v b0 b1 b2) =
      (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
        (if v.val < b0.val ∧ b0.val < b1.val ∧ b1.val < b2.val then
          statWeight (lehmer4 (σ.val v).val (σ.val b0).val (σ.val b1).val (σ.val b2).val) 0 else 0) +
        (if b0.val < v.val ∧ v.val < b1.val ∧ b1.val < b2.val then
          statWeight (lehmer4 (σ.val b0).val (σ.val v).val (σ.val b1).val (σ.val b2).val) 1 else 0) +
        (if b0.val < b1.val ∧ b1.val < v.val ∧ v.val < b2.val then
          statWeight (lehmer4 (σ.val b0).val (σ.val b1).val (σ.val v).val (σ.val b2).val) 2 else 0) +
        (if b0.val < b1.val ∧ b1.val < b2.val ∧ b2.val < v.val then
          statWeight (lehmer4 (σ.val b0).val (σ.val b1).val (σ.val b2).val (σ.val v).val) 3 else 0)) := by
    apply sumInt_congr; intro v; apply sumInt_congr; intro b0; apply sumInt_congr; intro b1; apply sumInt_congr; intro b2
    unfold statAt insert4
    by_cases hc : b0.val < b1.val ∧ b1.val < b2.val ∧ v ≠ b0 ∧ v ≠ b1 ∧ v ≠ b2
    · rw [if_pos hc]
      have h0 : v.val ≠ b0.val := fun h => hc.2.2.1 (Fin.ext h)
      have h1 : v.val ≠ b1.val := fun h => hc.2.2.2.1 (Fin.ext h)
      have h2 : v.val ≠ b2.val := fun h => hc.2.2.2.2 (Fin.ext h)
      have hb01 := hc.1; have hb12 := hc.2.1
      by_cases c0 : v.val < b0.val
      · simp [c0, hb01, hb12, show ¬ (b0.val < v.val) by omega, show ¬ (b1.val < v.val) by omega, show ¬ (b2.val < v.val) by omega]
      · by_cases c1 : v.val < b1.val
        · have h0' : b0.val < v.val := by omega
          simp [c0, c1, h0', hb01, hb12, show ¬ (b1.val < v.val) by omega, show ¬ (b2.val < v.val) by omega]
        · by_cases c2 : v.val < b2.val
          · have h1' : b1.val < v.val := by omega
            simp [c0, c1, c2, h1', hb01, hb12, show ¬ (b2.val < v.val) by omega]
          · have h2' : b2.val < v.val := by omega
            simp [c0, c1, c2, h2', hb01, hb12]
    · rw [if_neg hc]
      have z0 : ¬ (v.val < b0.val ∧ b0.val < b1.val ∧ b1.val < b2.val) := fun h =>
        hc ⟨h.2.1, h.2.2, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩
      have z1 : ¬ (b0.val < v.val ∧ v.val < b1.val ∧ b1.val < b2.val) := fun h =>
        hc ⟨by omega, h.2.2, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩
      have z2 : ¬ (b0.val < b1.val ∧ b1.val < v.val ∧ v.val < b2.val) := fun h =>
        hc ⟨h.1, by omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩
      have z3 : ¬ (b0.val < b1.val ∧ b1.val < b2.val ∧ b2.val < v.val) := fun h =>
        hc ⟨h.1, h.2.1, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega, fun e => by rw [e] at h; omega⟩
      simp [z0, z1, z2, z3]
  rw [hlhs]
  simp only [sumInt_add]
  -- Swap `v` into position 0, 1, 2, 3 in the 4 sums so all 4 share `(x0, x1, x2, x3)`!
  have s1 : (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
      if b0.val < v.val ∧ v.val < b1.val ∧ b1.val < b2.val then
        statWeight (lehmer4 (σ.val b0).val (σ.val v).val (σ.val b1).val (σ.val b2).val) 1 else 0) =
    (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
      if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 1 else 0) := sumInt_swap _
  have s2 : (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
      if b0.val < b1.val ∧ b1.val < v.val ∧ v.val < b2.val then
        statWeight (lehmer4 (σ.val b0).val (σ.val b1).val (σ.val v).val (σ.val b2).val) 2 else 0) =
    (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
      if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 2 else 0) := by
    rw [sumInt_swap]; apply sumInt_congr; intro x0; rw [sumInt_swap]
  have s3 : (sumInt n fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
      if b0.val < b1.val ∧ b1.val < b2.val ∧ b2.val < v.val then
        statWeight (lehmer4 (σ.val b0).val (σ.val b1).val (σ.val b2).val (σ.val v).val) 3 else 0) =
    (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
      if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 3 else 0) := by
    rw [sumInt_swap]; apply sumInt_congr; intro x0
    rw [sumInt_swap]; apply sumInt_congr; intro x1; rw [sumInt_swap]
  rw [s1, s2, s3]
  simp only [← sumInt_add]
  have hleh24 : ∀ a b c d : Nat, lehmer4 a b c d < 24 := by
    intro a b c d; unfold lehmer4 lt1
    split <;> split <;> split <;> split <;> split <;> split <;> omega
  have hzero : ∀ x0 x1 x2 x3 : Fin n,
      (if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 0 else 0) +
      (if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 1 else 0) +
      (if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 2 else 0) +
      (if x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val then
        statWeight (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val) 3 else 0) = 0 := by
    intro x0 x1 x2 x3
    by_cases h : x0.val < x1.val ∧ x1.val < x2.val ∧ x2.val < x3.val
    · rw [if_pos h, if_pos h, if_pos h, if_pos h]
      exact statWeight_zero_sum _ (hleh24 _ _ _ _)
    · simp [h]
  simp only [hzero, sumInt_zero]

/-- Filtered 140 permutations of `S_7` matching `statSplits` in exact order! -/
def permsStat140 : List P7 :=
  allPerms7P7.filter fun π => decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6)

private def insert4Nat (v a0 a1 a2 : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if v < a0 then (v, a0, a1, a2, 0)
  else if v < a1 then (a0, v, a1, a2, 1)
  else if v < a2 then (a0, a1, v, a2, 2)
  else (a0, a1, a2, v, 3)

private def checkPermsStat140 : Bool :=
  (permsStat140.map fun π =>
    let (va0, va1, va2, va3, _) := insert4Nat π.v0 π.v1 π.v2 π.v3
    let (vb0, vb1, vb2, vb3, vr) := insert4Nat π.v0 π.v4 π.v5 π.v6
    (va0, va1, va2, va3, vb0, vb1, vb2, vb3, vr)) ==
  (statSplits.map fun sp => (sp.va0, sp.va1, sp.va2, sp.va3, sp.vb0, sp.vb1, sp.vb2, sp.vb3, sp.vRank))

theorem permsStat140_eq_statSplits : checkPermsStat140 = true := by decide +kernel

/-- Helper: if any of 9 decidable propositions holds and `0 ≤ B`, their indicator sum is `≥ B`. -/
private theorem le_sum9_ite (B : Int) (hB : 0 ≤ B)
    (P0 P1 P2 P3 P4 P5 P6 P7 P8 : Prop)
    [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    [Decidable P5] [Decidable P6] [Decidable P7] [Decidable P8]
    (h : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ P8) :
    B ≤ (if P0 then B else 0) + (if P1 then B else 0) + (if P2 then B else 0) +
        (if P3 then B else 0) + (if P4 then B else 0) + (if P5 then B else 0) +
        (if P6 then B else 0) + (if P7 then B else 0) + (if P8 then B else 0) := by
  have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then B else 0) := fun P _ => by split <;> omega
  have h0 := hnn P0; have h1 := hnn P1; have h2 := hnn P2
  have h3 := hnn P3; have h4 := hnn P4; have h5 := hnn P5
  have h6 := hnn P6; have h7 := hnn P7; have h8 := hnn P8
  cases h with
  | inl hp => rw [if_pos hp]; omega
  | inr h => cases h with
    | inl hp => rw [if_pos hp]; omega
    | inr h => cases h with
      | inl hp => rw [if_pos hp]; omega
      | inr h => cases h with
        | inl hp => rw [if_pos hp]; omega
        | inr h => cases h with
          | inl hp => rw [if_pos hp]; omega
          | inr h => cases h with
            | inl hp => rw [if_pos hp]; omega
            | inr h => cases h with
              | inl hp => rw [if_pos hp]; omega
              | inr h => cases h with
                | inl hp => rw [if_pos hp]; omega
                | inr hp => rw [if_pos hp]; omega

/-- Overlap count bound: number of `(v, a0, a1, a2, b0, b1, b2) ∈ (Fin n)^7` where
    `v ∉ A, v ∉ B` and `A ∩ B ≠ ∅` is at most `9 * n^6`. -/
theorem overlap33_bound {n : Nat} (B : Int) (hB : 0 ≤ B)
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int)
    (hF : ∀ v a0 a1 a2 b0 b1 b2, -B ≤ F v a0 a1 a2 b0 b1 b2 ∧ F v a0 a1 a2 b0 b1 b2 ≤ B) :
    -(9 * B * (n : Int) ^ 6) ≤
      (sumInt n fun v => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
       sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
         if (a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2)
         then F v a0 a1 a2 b0 b1 b2 else 0) ∧
      (sumInt n fun v => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
       sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
         if (a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2)
         then F v a0 a1 a2 b0 b1 b2 else 0) ≤ 9 * B * (n : Int) ^ 6 := by
  have hpow6 : (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * B))))) = B * (n : Int) ^ 6 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.mul_comm B]
    simp only [Int.mul_assoc]
  have hkill_b2 : ∀ (x : Fin n), (sumInt n fun b2 => if x = b2 then B else 0) = B := by
    intro x
    have : (sumInt n fun b2 => if x = b2 then B else 0) = (sumInt n fun b2 => if b2 = x then B else 0) := by
      apply sumInt_congr; intro b2; by_cases h : b2 = x <;> simp [h, Ne.symm]
    rw [this, sumInt_single]
  have hkill_b1 : ∀ (x : Fin n), (sumInt n fun b1 => sumInt n fun b2 => if x = b1 then B else 0) = (n : Int) * B := by
    intro x
    have : ∀ b1 : Fin n, (sumInt n fun b2 => if x = b1 then B else 0) = if b1 = x then (n : Int) * B else 0 := by
      intro b1; by_cases h : b1 = x
      · subst h; simp [sumInt_const]
      · simp [h, Ne.symm h, sumInt_zero]
    rw [sumInt_congr this, sumInt_single]
  have hkill_b0 : ∀ (x : Fin n), (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => if x = b0 then B else 0) =
      (n : Int) * ((n : Int) * B) := by
    intro x
    have : ∀ b0 : Fin n, (sumInt n fun b1 => sumInt n fun b2 => if x = b0 then B else 0) =
          if b0 = x then (n : Int) * ((n : Int) * B) else 0 := by
      intro b0; by_cases h : b0 = x
      · subst h; simp [sumInt_const]
      · simp [h, Ne.symm h, sumInt_zero]
    rw [sumInt_congr this, sumInt_single]
  have hsum9 : (sumInt n fun v => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
       sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
         (if a0 = b0 then B else 0) + (if a0 = b1 then B else 0) + (if a0 = b2 then B else 0) +
         (if a1 = b0 then B else 0) + (if a1 = b1 then B else 0) + (if a1 = b2 then B else 0) +
         (if a2 = b0 then B else 0) + (if a2 = b1 then B else 0) + (if a2 = b2 then B else 0)) =
      9 * B * (n : Int) ^ 6 := by
    simp only [sumInt_add]
    simp only [hkill_b0, hkill_b1, hkill_b2]
    simp only [sumInt_const, hpow6]
    rw [Int.mul_assoc 9 B]; omega
  constructor
  · rw [← hsum9, ← sumInt_neg]; simp only [← sumInt_neg]
    apply sumInt_le; intro v; apply sumInt_le; intro a0; apply sumInt_le; intro a1; apply sumInt_le; intro a2
    apply sumInt_le; intro b0; apply sumInt_le; intro b1; apply sumInt_le; intro b2
    have hf := (hF v a0 a1 a2 b0 b1 b2).1
    by_cases h : a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2
    · rw [if_pos h]
      have hge := le_sum9_ite B hB (a0 = b0) (a0 = b1) (a0 = b2) (a1 = b0) (a1 = b1) (a1 = b2) (a2 = b0) (a2 = b1) (a2 = b2) h
      omega
    · rw [if_neg h]
      have hnn : ∀ (P : Prop) [Decidable P], (if P then B else 0) ≥ 0 := fun P _ => by split <;> omega
      have n0 := hnn (a0 = b0); have n1 := hnn (a0 = b1); have n2 := hnn (a0 = b2)
      have n3 := hnn (a1 = b0); have n4 := hnn (a1 = b1); have n5 := hnn (a1 = b2)
      have n6 := hnn (a2 = b0); have n7 := hnn (a2 = b1); have n8 := hnn (a2 = b2)
      omega
  · rw [← hsum9]
    apply sumInt_le; intro v; apply sumInt_le; intro a0; apply sumInt_le; intro a1; apply sumInt_le; intro a2
    apply sumInt_le; intro b0; apply sumInt_le; intro b1; apply sumInt_le; intro b2
    have hf := (hF v a0 a1 a2 b0 b1 b2).2
    by_cases h : a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2
    · rw [if_pos h]
      have hge := le_sum9_ite B hB (a0 = b0) (a0 = b1) (a0 = b2) (a1 = b0) (a1 = b1) (a1 = b2) (a2 = b0) (a2 = b1) (a2 = b2) h
      omega
    · rw [if_neg h]
      have hnn : ∀ (P : Prop) [Decidable P], (if P then B else 0) ≥ 0 := fun P _ => by split <;> omega
      have n0 := hnn (a0 = b0); have n1 := hnn (a0 = b1); have n2 := hnn (a0 = b2)
      have n3 := hnn (a1 = b0); have n4 := hnn (a1 = b1); have n5 := hnn (a1 = b2)
      have n6 := hnn (a2 = b0); have n7 := hnn (a2 = b1); have n8 := hnn (a2 = b2)
      omega

/-- **Main Order-7 Finite Vertex-Stationarity Bound**:
    For every `n ≥ 1` and every maximizer `σ : Perm n` of `count2413`:
    `-(15 * maxStatBound * n ^ 6) ≤ sumInc7 n (fun W => statSingle (standardizeP7 (subRawP7 σ W)))`. -/
theorem sumInc7_statSingle_bound {n : Nat} (hn : 1 ≤ n) (σ : Perm n)
    (hmax : ∀ σ' : Perm n, count2413 σ' ≤ count2413 σ) :
    -(15 * maxStatBound * (n : Int) ^ 6) ≤
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
  -- Step 1: Bound `|∑_v deg2413 σ v * h_W(v)| ≤ 6 * maxStatBound * n^6`!
  let hW : Fin n → Int := fun v => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => statAt σ v b0 b1 b2
  have hhW_zero : sumInt n hW = 0 := sum_statAt_zero σ
  have hhW_bnd : ∀ v : Fin n, -(maxStatBound * (n : Int) ^ 3) ≤ hW v ∧ hW v ≤ maxStatBound * (n : Int) ^ 3 := by
    intro v
    have hpt : ∀ b0 b1 b2 : Fin n, -maxStatBound ≤ statAt σ v b0 b1 b2 ∧ statAt σ v b0 b1 b2 ≤ maxStatBound := by
      intro b0 b1 b2; unfold statAt
      split
      · exact statWeight_bounded _ _
      · constructor <;> (unfold maxStatBound; omega)
    have h1 := fun b0 b1 => sumInt_abs_le (hpt b0 b1)
    have h2 := fun b0 => sumInt_abs_le (h1 b0)
    have h3 := sumInt_abs_le h2
    have hpow3 : (n : Int) * ((n : Int) * ((n : Int) * maxStatBound)) = maxStatBound * (n : Int) ^ 3 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; rw [Int.mul_comm maxStatBound]; simp [Int.mul_assoc]
    rw [hpow3] at h3; exact h3
  have hprod_bnd : -(6 * maxStatBound * (n : Int) ^ 6) ≤ (sumInt n fun v => (deg2413 σ v : Int) * hW v) := by
    have hn_pos : (0 : Int) < (n : Int) := by omega
    suffices -(6 * maxStatBound * (n : Int) ^ 7) ≤ (n : Int) * (sumInt n fun v => (deg2413 σ v : Int) * hW v) by
      have h7 : -(6 * maxStatBound * (n : Int) ^ 7) = (n : Int) * (-(6 * maxStatBound * (n : Int) ^ 6)) := by
        have hp : (n : Int) ^ 7 = (n : Int) ^ 6 * (n : Int) := Int.pow_succ (n : Int) 6
        rw [hp, Int.mul_neg, ← Int.mul_assoc (6 * maxStatBound), Int.mul_comm (n : Int)]
      rw [h7] at this
      exact Int.le_of_mul_le_mul_left this hn_pos
    have hshift : (n : Int) * (sumInt n fun v => (deg2413 σ v : Int) * hW v) =
        sumInt n fun v => ((n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int)) * hW v := by
      rw [← sumInt_mul_left]
      have h0 : 4 * (count2413 σ : Int) * sumInt n hW = 0 := by rw [hhW_zero]; omega
      have hsub : (sumInt n fun v => ((n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int)) * hW v) =
                  (sumInt n fun v => (n : Int) * ((deg2413 σ v : Int) * hW v)) -
                  4 * (count2413 σ : Int) * sumInt n hW := by
        rw [← sumInt_mul_left, ← sumInt_sub]
        apply sumInt_congr; intro v; rw [Int.sub_mul, Int.mul_assoc]
      rw [hsub, h0]; omega
    rw [hshift]
    have hpt : ∀ v : Fin n, -(6 * maxStatBound * (n : Int) ^ 6) ≤
        ((n : Int) * (deg2413 σ v : Int) - 4 * (count2413 σ : Int)) * hW v := by
      intro v
      have hd := deg2413_balance σ hmax v
      have hw := hhW_bnd v
      -- For `|a| ≤ A` and `|b| ≤ B`, `-A * B ≤ a * b`!
      have hmul_abs : ∀ (a b A B : Int), -A ≤ a → a ≤ A → -B ≤ b → b ≤ B → -(A * B) ≤ a * b := by
        intro a b A B ha1 ha2 hb1 hb2
        by_cases ha : 0 ≤ a
        · have h1 := Int.mul_le_mul_of_nonneg_left hb1 ha
          have h2 : a * (-B) = -(a * B) := Int.mul_neg a B
          have hB : 0 ≤ B := by omega
          have h3 := Int.mul_le_mul_of_nonneg_right ha2 hB
          omega
        · have hneg_a : 0 ≤ -a := by omega
          have h1 := Int.mul_le_mul_of_nonneg_left hb2 hneg_a
          have h2 : (-a) * b = -(a * b) := Int.neg_mul a b
          have hB : 0 ≤ B := by omega
          have h3 := Int.mul_le_mul_of_nonneg_right (show -a ≤ A by omega) hB
          omega
      have hm := hmul_abs _ _ (6 * (n : Int) ^ 3) (maxStatBound * (n : Int) ^ 3) hd.1 hd.2 hw.1 hw.2
      have h6 : (6 * (n : Int) ^ 3) * (maxStatBound * (n : Int) ^ 3) = 6 * maxStatBound * (n : Int) ^ 6 := by
        have hp : (n : Int) ^ 3 * (n : Int) ^ 3 = (n : Int) ^ 6 := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
        calc (6 * (n : Int) ^ 3) * (maxStatBound * (n : Int) ^ 3)
            = 6 * maxStatBound * ((n : Int) ^ 3 * (n : Int) ^ 3) := by
              rw [Int.mul_assoc 6, Int.mul_left_comm ((n : Int) ^ 3) maxStatBound, ← Int.mul_assoc 6 maxStatBound]
          _ = 6 * maxStatBound * (n : Int) ^ 6 := by rw [hp]
      rw [h6] at hm; exact hm
    have hs := sumInt_le (f := fun _ => -(6 * maxStatBound * (n : Int) ^ 6)) hpt
    rw [sumInt_const] at hs
    have h7 : (n : Int) * (-(6 * maxStatBound * (n : Int) ^ 6)) = -(6 * maxStatBound * (n : Int) ^ 7) := by
      have hp : (n : Int) ^ 7 = (n : Int) ^ 6 * (n : Int) := Int.pow_succ (n : Int) 6
      rw [hp, Int.mul_neg, ← Int.mul_assoc (6 * maxStatBound), Int.mul_comm (n : Int)]
    rw [h7] at hs; exact hs
  -- Step 2: Expand `∑_v deg2413 σ v * hW v = sumDistinct7 n G + overlap`!
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun v a0 a1 a2 b0 b1 b2 => ind2413At σ v a0 a1 a2 * statAt σ v b0 b1 b2
  have hexp : (sumInt n fun v => (deg2413 σ v : Int) * hW v) =
      sumDistinct7 n G +
      (sumInt n fun v => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
       sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
         if (a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2)
         then G v a0 a1 a2 b0 b1 b2 else 0) := by
    have hmul : ∀ v : Fin n, (deg2413 σ v : Int) * hW v =
        sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
        sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => G v a0 a1 a2 b0 b1 b2 := by
      intro v
      rw [← sum_ind2413At_eq_deg σ v]
      dsimp [hW, G]
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a0
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a1
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a2
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b0
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b1
      rw [← sumInt_mul_left]
    rw [sumInt_congr hmul]; unfold sumDistinct7
    simp only [← sumInt_add]
    apply sumInt_congr; intro v; apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
    apply sumInt_congr; intro b0; apply sumInt_congr; intro b1; apply sumInt_congr; intro b2
    by_cases hG0 : a0.val < a1.val ∧ a1.val < a2.val ∧ v ≠ a0 ∧ v ≠ a1 ∧ v ≠ a2 ∧
                   b0.val < b1.val ∧ b1.val < b2.val ∧ v ≠ b0 ∧ v ≠ b1 ∧ v ≠ b2
    · by_cases hov : a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2
      · have hnd : ¬ allDistinct7 v a0 a1 a2 b0 b1 b2 := by
          intro hd; cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.1 h
          | inr hov => cases hov with
            | inl h => exact hd.2.2.2.2.2.2.2.2.2.1 h
            | inr hov => cases hov with
              | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.1 h
              | inr hov => cases hov with
                | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1 h
                | inr hov => cases hov with
                  | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
                  | inr hov => cases hov with
                    | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
                    | inr hov => cases hov with
                      | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
                      | inr hov => cases hov with
                        | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
                        | inr h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
        rw [if_neg hnd, if_pos hov]; omega
      · have hd : allDistinct7 v a0 a1 a2 b0 b1 b2 := by
          have hne : ∀ x y : Fin n, x.val < y.val → x ≠ y := fun x y h e => by have := congrArg Fin.val e; omega
          have ha01 := hG0.1; have ha12 := hG0.2.1
          have hb01 := hG0.2.2.2.2.2.1; have hb12 := hG0.2.2.2.2.2.2.1
          exact ⟨hG0.2.2.1, hG0.2.2.2.1, hG0.2.2.2.2.1, hG0.2.2.2.2.2.2.2.1, hG0.2.2.2.2.2.2.2.2.1, hG0.2.2.2.2.2.2.2.2.2,
                 hne _ _ ha01, hne _ _ (by omega),
                 fun h => hov (Or.inl h), fun h => hov (Or.inr (Or.inl h)), fun h => hov (Or.inr (Or.inr (Or.inl h))),
                 hne _ _ ha12,
                 fun h => hov (Or.inr (Or.inr (Or.inr (Or.inl h)))), fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                 fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
                 fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                 fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
                 fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
                 hne _ _ hb01, hne _ _ (by omega), hne _ _ hb12⟩
        rw [if_pos hd, if_neg hov]; omega
    · have hGz : G v a0 a1 a2 b0 b1 b2 = 0 := by
        dsimp [G]; unfold ind2413At statAt
        by_cases hA : a0.val < a1.val ∧ a1.val < a2.val ∧ v ≠ a0 ∧ v ≠ a1 ∧ v ≠ a2
        · have hB : ¬ (b0.val < b1.val ∧ b1.val < b2.val ∧ v ≠ b0 ∧ v ≠ b1 ∧ v ≠ b2) :=
            fun hb => hG0 ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
          rw [if_neg hB]; omega
        · rw [if_neg hA]; omega
      rw [hGz]; split <;> split <;> omega
  have hG_bnd : ∀ v a0 a1 a2 b0 b1 b2, -maxStatBound ≤ G v a0 a1 a2 b0 b1 b2 ∧ G v a0 a1 a2 b0 b1 b2 ≤ maxStatBound := by
    intro v a0 a1 a2 b0 b1 b2; dsimp [G]
    have h1 : ind2413At σ v a0 a1 a2 = 0 ∨ ind2413At σ v a0 a1 a2 = 1 := by
      unfold ind2413At; split
      · split <;> simp
      · simp
    have h2 : -maxStatBound ≤ statAt σ v b0 b1 b2 ∧ statAt σ v b0 b1 b2 ≤ maxStatBound := by
      unfold statAt; split
      · exact statWeight_bounded _ _
      · unfold maxStatBound; omega
    cases h1 with
    | inl h => rw [h, Int.zero_mul]; unfold maxStatBound; omega
    | inr h => rw [h, Int.one_mul]; exact h2
  have hov_bnd := overlap33_bound maxStatBound (by unfold maxStatBound; omega) G hG_bnd
  -- Step 3: Identify `sumDistinct7 n G = sumInc7 n (fun W => statSingle (standardizeP7 (subRawP7 σ W)))`!
  have hdisj_eq : sumDistinct7 n G =
      sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
    rw [sumDistinct7_eq_sumInc7]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    let p := subRawP7 σ w0 w1 w2 w3 w4 w5 w6
    have hdw := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
    have hdist := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
    rw [statSingle_standardize p hdist]
    have hpw_lt : ∀ a b : Nat, a < 7 → b < 7 →
        ((pick7 w0 w1 w2 w3 w4 w5 w6 a).val < (pick7 w0 w1 w2 w3 w4 w5 w6 b).val ↔ a < b) := by
      intro a b ha hb
      match a, ha, b, hb with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
      | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
      | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
      | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
        simp only [pick7]; omega
    have hpg : ∀ a : Nat, a < 7 → (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 a)).val = p.get a := by
      intro a ha; match a, ha with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    have hcon : ∀ π ∈ allPerms7P7,
        G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        if decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6) = true then
          let (va0, va1, va2, va3, _) := insert4Nat π.v0 π.v1 π.v2 π.v3
          let (vb0, vb1, vb2, vb3, vr) := insert4Nat π.v0 π.v4 π.v5 π.v6
          if is2413 (p.get va0) (p.get va1) (p.get va2) (p.get va3) then
            statWeight (lehmer4 (p.get vb0) (p.get vb1) (p.get vb2) (p.get vb3)) vr
          else 0
        else 0 := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have h0 := hval.1; have h1 := hval.2.1; have h2 := hval.2.2.1; have h3 := hval.2.2.2.1
      have h4 := hval.2.2.2.2.1; have h5 := hval.2.2.2.2.2.1; have h6 := hval.2.2.2.2.2.2.1
      have hlt12 := hpw_lt π.v1 π.v2 h1 h2; have hlt23 := hpw_lt π.v2 π.v3 h2 h3
      have hlt45 := hpw_lt π.v4 π.v5 h4 h5; have hlt56 := hpw_lt π.v5 π.v6 h5 h6
      have hne_w : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b → pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab e; have hlt1 := hpw_lt a b ha hb; have hlt2 := hpw_lt b a hb ha; rw [e] at hlt1 hlt2; omega
      dsimp only [G]; unfold ind2413At statAt
      by_cases hord : π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6
      · simp only [hord, decide_true, ↓reduceIte]
        have hA : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 :=
          ⟨hlt12.mpr hord.1, hlt23.mpr hord.2.1,
           hne_w _ _ h0 h1 hval.2.2.2.2.2.2.2.1, hne_w _ _ h0 h2 hval.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h3 hval.2.2.2.2.2.2.2.2.2.1⟩
        have hB : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val ∧
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 :=
          ⟨hlt45.mpr hord.2.2.1, hlt56.mpr hord.2.2.2,
           hne_w _ _ h0 h4 hval.2.2.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h5 hval.2.2.2.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        rw [if_pos hA, if_pos hB]
        have hins : ∀ a b c : Nat, a < 7 → b < 7 → c < 7 →
            let (x0, x1, x2, x3, r) := insert4 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0)
                                               (pick7 w0 w1 w2 w3 w4 w5 w6 a)
                                               (pick7 w0 w1 w2 w3 w4 w5 w6 b)
                                               (pick7 w0 w1 w2 w3 w4 w5 w6 c)
            let (y0, y1, y2, y3, r') := insert4Nat π.v0 a b c
            (σ.val x0).val = p.get y0 ∧ (σ.val x1).val = p.get y1 ∧
            (σ.val x2).val = p.get y2 ∧ (σ.val x3).val = p.get y3 ∧ r = r' := by
          intro a b c ha hb hc; unfold insert4 insert4Nat
          by_cases c0 : π.v0 < a
          · have c0' := (hpw_lt _ _ h0 ha).mpr c0
            simp [c0, c0', hpg _ h0, hpg _ ha, hpg _ hb, hpg _ hc]
          · have nc0' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 a).val) :=
              fun h => c0 ((hpw_lt _ _ h0 ha).mp h)
            by_cases c1 : π.v0 < b
            · have c1' := (hpw_lt _ _ h0 hb).mpr c1
              simp [c0, c1, nc0', c1', hpg _ h0, hpg _ ha, hpg _ hb, hpg _ hc]
            · have nc1' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 b).val) :=
                fun h => c1 ((hpw_lt _ _ h0 hb).mp h)
              by_cases c2 : π.v0 < c
              · have c2' := (hpw_lt _ _ h0 hc).mpr c2
                simp [c0, c1, c2, nc0', nc1', c2', hpg _ h0, hpg _ ha, hpg _ hb, hpg _ hc]
              · have nc2' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 c).val) :=
                  fun h => c2 ((hpw_lt _ _ h0 hc).mp h)
                simp [c0, c1, c2, nc0', nc1', nc2', hpg _ h0, hpg _ ha, hpg _ hb, hpg _ hc]
        have hiA := hins π.v1 π.v2 π.v3 h1 h2 h3
        have hiB := hins π.v4 π.v5 π.v6 h4 h5 h6
        dsimp only at hiA hiB ⊢
        rw [hiA.1, hiA.2.1, hiA.2.2.1, hiA.2.2.2.1, hiB.1, hiB.2.1, hiB.2.2.1, hiB.2.2.2.1, hiB.2.2.2.2]
        split <;> simp
      · simp only [hord, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hA : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                      (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                      pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                      pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                      pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v3
        · have hB : ¬ ((pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val ∧
                       (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val ∧
                       pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
                       pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
                       pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) := fun hb =>
            hord ⟨hlt12.mp hA.1, hlt23.mp hA.2.1, hlt45.mp hb.1, hlt56.mp hb.2.1⟩
          rw [if_neg hB]; omega
        · rw [if_neg hA]; omega
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
    have hflt : allPerms7P7.filter (fun π => decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6)) = permsStat140 := rfl
    rw [hflt]
    -- Use `permsStat140_eq_statSplits` to rewrite `sumListInt permsStat140` to `statSingle p`!
    have hmap : ∀ (α β γ : Type) (l1 : List α) (l2 : List β) (f1 : α → γ) (f2 : β → γ) (g : γ → Int),
        l1.map f1 = l2.map f2 → sumListInt l1 (fun x => g (f1 x)) = sumListInt l2 (fun y => g (f2 y)) := by
      intro α β γ l1 l2 f1 f2 g heq
      have hm : ∀ (δ : Type) (l : List δ) (f : δ → γ), sumListInt l (fun x => g (f x)) = sumListInt (l.map f) g := by
        intro δ l f; induction l with
        | nil => rfl
        | cons a tl ih => simp only [List.map_cons, sumListInt_cons, ih]
      rw [hm _ l1 f1, hm _ l2 f2, heq]
    have hstat_eq := hmap P7 StatSplit (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      permsStat140 statSplits
      (fun π =>
        let (va0, va1, va2, va3, _) := insert4Nat π.v0 π.v1 π.v2 π.v3
        let (vb0, vb1, vb2, vb3, vr) := insert4Nat π.v0 π.v4 π.v5 π.v6
        (va0, va1, va2, va3, vb0, vb1, vb2, vb3, vr))
      (fun sp => (sp.va0, sp.va1, sp.va2, sp.va3, sp.vb0, sp.vb1, sp.vb2, sp.vb3, sp.vRank))
      (fun t => if is2413 (p.get t.1) (p.get t.2.1) (p.get t.2.2.1) (p.get t.2.2.2.1) then
                  statWeight (lehmer4 (p.get t.2.2.2.2.1) (p.get t.2.2.2.2.2.1)
                                      (p.get t.2.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.2.1)) t.2.2.2.2.2.2.2.2
                else 0)
      (eq_of_beq permsStat140_eq_statSplits)
    have hstat_rhs : statSingle p =
        sumListInt statSplits (fun sp =>
          if is2413 (p.get sp.va0) (p.get sp.va1) (p.get sp.va2) (p.get sp.va3) then
            statWeight (lehmer4 (p.get sp.vb0) (p.get sp.vb1) (p.get sp.vb2) (p.get sp.vb3)) sp.vRank
          else 0) := by
      unfold statSingle
      apply foldl_eq_sumListInt
      intro acc sp
      by_cases h : is2413 (p.get sp.va0) (p.get sp.va1) (p.get sp.va2) (p.get sp.va3) = true <;> simp [h]
    rw [hstat_rhs]
    exact hstat_eq
  rw [← hdisj_eq]
  have h15 : -(15 * maxStatBound * (n : Int) ^ 6) =
      -(6 * maxStatBound * (n : Int) ^ 6) - 9 * maxStatBound * (n : Int) ^ 6 := by
    rw [Int.mul_assoc 15, Int.mul_assoc 6, Int.mul_assoc 9]
    have : (15 : Int) = 6 + 9 := rfl
    rw [this, Int.add_mul]; omega
  rw [h15]
  omega

end Perm2413Record
