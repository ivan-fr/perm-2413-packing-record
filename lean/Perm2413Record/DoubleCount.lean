import Perm2413Record.Defs
import Perm2413Record.Cert.OrbitCover

/-!
# Universal Finite Double-Counting, `C_4` Rotation Averaging, and Binomial Identities

100% pure Lean 4.36.0 core (zero Mathlib):
- `sumInc7` / `sumDistinct7` and the universal 7-tuple sorting bijection `sumDistinct7_eq_sumInc7`.
- `standardizeP7_perm7`: for any 7 distinct indices, `standardizeP7 (subRawP7 σ W)` is a valid `Perm 7`
  with identical pairwise `<` order to `subRawP7 σ W`.
- `count2413_rot90` and `sumInc7_rot90`: exact invariance under 90-degree rotation `rot90`.
- `sumInc7_count2413`: `∑_{W inc 7} count2413P7 (subRawP7 σ W) = count2413 σ * countInc3 (n - 4)`.
- Exact Pascal identities: `countInc3 m = choose3 m`, `countInc4 n = choose4 n`, and
  `35 * countInc7 n = choose4 n * choose3 (n - 4)`.
-/

namespace Perm2413Record

open Perm2413Record.Cert

-- ============================================================================
-- 1. Strictly Increasing 7-Tuple Sums & Distinct 7-Tuple Sums
-- ============================================================================

def sumInc7 (n : Nat) (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
  sumInt n fun i4 => sumInt n fun i5 => sumInt n fun i6 =>
    if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
       i3.val < i4.val ∧ i4.val < i5.val ∧ i5.val < i6.val
    then F i0 i1 i2 i3 i4 i5 i6 else 0

def allDistinct7 {n : Nat} (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧ x0 ≠ x6 ∧
  x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧ x1 ≠ x6 ∧
  x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧
  x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧
  x4 ≠ x5 ∧ x4 ≠ x6 ∧
  x5 ≠ x6

instance {n : Nat} (x0 x1 x2 x3 x4 x5 x6 : Fin n) :
    Decidable (allDistinct7 x0 x1 x2 x3 x4 x5 x6) := by
  unfold allDistinct7
  infer_instance

def sumDistinct7 (n : Nat) (G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
  sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 =>
    if allDistinct7 x0 x1 x2 x3 x4 x5 x6 then G x0 x1 x2 x3 x4 x5 x6 else 0

theorem sumInc7_add {n : Nat} (F G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumInc7 n (fun i0 i1 i2 i3 i4 i5 i6 => F i0 i1 i2 i3 i4 i5 i6 + G i0 i1 i2 i3 i4 i5 i6) =
    sumInc7 n F + sumInc7 n G := by
  unfold sumInc7
  simp only [← sumInt_add]
  apply sumInt_congr; intro i0; apply sumInt_congr; intro i1; apply sumInt_congr; intro i2
  apply sumInt_congr; intro i3; apply sumInt_congr; intro i4; apply sumInt_congr; intro i5
  apply sumInt_congr; intro i6
  split <;> omega

theorem sumInc7_mul_left {n : Nat} (c : Int) (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumInc7 n (fun i0 i1 i2 i3 i4 i5 i6 => c * F i0 i1 i2 i3 i4 i5 i6) = c * sumInc7 n F := by
  unfold sumInc7
  simp only [← sumInt_mul_left]
  apply sumInt_congr; intro i0; apply sumInt_congr; intro i1; apply sumInt_congr; intro i2
  apply sumInt_congr; intro i3; apply sumInt_congr; intro i4; apply sumInt_congr; intro i5
  apply sumInt_congr; intro i6
  split
  · rfl
  · omega

theorem sumInc7_le {n : Nat} {F G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ i0 i1 i2 i3 i4 i5 i6,
      i0.val < i1.val → i1.val < i2.val → i2.val < i3.val →
      i3.val < i4.val → i4.val < i5.val → i5.val < i6.val →
      F i0 i1 i2 i3 i4 i5 i6 ≤ G i0 i1 i2 i3 i4 i5 i6) :
    sumInc7 n F ≤ sumInc7 n G := by
  unfold sumInc7
  apply sumInt_le; intro i0; apply sumInt_le; intro i1; apply sumInt_le; intro i2
  apply sumInt_le; intro i3; apply sumInt_le; intro i4; apply sumInt_le; intro i5
  apply sumInt_le; intro i6
  split
  · rename_i hc
    exact h i0 i1 i2 i3 i4 i5 i6 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  · exact Int.le_refl 0

theorem sumInc7_congr {n : Nat} {F G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ i0 i1 i2 i3 i4 i5 i6,
      i0.val < i1.val → i1.val < i2.val → i2.val < i3.val →
      i3.val < i4.val → i4.val < i5.val → i5.val < i6.val →
      F i0 i1 i2 i3 i4 i5 i6 = G i0 i1 i2 i3 i4 i5 i6) :
    sumInc7 n F = sumInc7 n G := by
  unfold sumInc7
  apply sumInt_congr; intro i0; apply sumInt_congr; intro i1; apply sumInt_congr; intro i2
  apply sumInt_congr; intro i3; apply sumInt_congr; intro i4; apply sumInt_congr; intro i5
  apply sumInt_congr; intro i6
  split
  · rename_i hc
    exact h i0 i1 i2 i3 i4 i5 i6 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  · rfl

theorem sumInc7_const (n : Nat) (c : Int) :
    sumInc7 n (fun _ _ _ _ _ _ _ => c) = (countInc7 n : Int) * c := by
  unfold sumInc7 countInc7
  -- Direct rewrite via `sumInt_mul_right` and `sumInt_ofNat`
  have h1 : (sumInt n fun i0 => sumInt n fun i1 => sumInt n fun i2 => sumInt n fun i3 =>
      sumInt n fun i4 => sumInt n fun i5 => sumInt n fun i6 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           i3.val < i4.val ∧ i4.val < i5.val ∧ i5.val < i6.val
        then (1 : Int) else 0) =
      (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
      sumNat n fun i4 => sumNat n fun i5 => sumNat n fun i6 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           i3.val < i4.val ∧ i4.val < i5.val ∧ i5.val < i6.val
        then 1 else 0 : Int) := by
    simp only [← sumInt_ofNat]
    apply sumInt_congr; intro i0; apply sumInt_congr; intro i1; apply sumInt_congr; intro i2
    apply sumInt_congr; intro i3; apply sumInt_congr; intro i4; apply sumInt_congr; intro i5
    apply sumInt_congr; intro i6
    split <;> rfl
  rw [← h1]
  simp only [← sumInt_mul_right]
  apply sumInt_congr; intro i0; apply sumInt_congr; intro i1; apply sumInt_congr; intro i2
  apply sumInt_congr; intro i3; apply sumInt_congr; intro i4; apply sumInt_congr; intro i5
  apply sumInt_congr; intro i6
  split <;> omega

-- ============================================================================
-- 2. Rank-Standardization of Any 7 Distinct Natural Numbers
-- ============================================================================

/-- Any 7 pairwise-distinct `Nat`s have ranks in `0..6` forming a valid `Perm 7`,
    and preserving `<` identically. -/
theorem rankInP7_lt_7 (p : P7) (a : Fin 7) : rankInP7 p (p.get a.val) < 7 := by
  unfold rankInP7 lt1
  match a with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
    simp only [P7.get]
    split <;> try split <;> try split <;> try split <;> try split <;> try split <;> try split <;> omega

theorem rankInP7_lt_of_lt (p : P7) (a b : Fin 7) (hlt : p.get a.val < p.get b.val) :
    rankInP7 p (p.get a.val) < rankInP7 p (p.get b.val) := by
  unfold rankInP7 lt1
  have hmon : ∀ z : Nat, (if z < p.get a.val then 1 else 0) ≤ (if z < p.get b.val then 1 else 0) := by
    intro z; split <;> split <;> omega
  have h0 := hmon p.v0; have h1 := hmon p.v1; have h2 := hmon p.v2
  have h3 := hmon p.v3; have h4 := hmon p.v4; have h5 := hmon p.v5; have h6 := hmon p.v6
  match a with
  | ⟨0, h⟩ =>
    have hs : (if p.v0 < p.get (⟨0, h⟩ : Fin 7).val then 1 else 0) < (if p.v0 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨0, h⟩ : Fin 7).val = p.v0 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨1, h⟩ =>
    have hs : (if p.v1 < p.get (⟨1, h⟩ : Fin 7).val then 1 else 0) < (if p.v1 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨1, h⟩ : Fin 7).val = p.v1 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨2, h⟩ =>
    have hs : (if p.v2 < p.get (⟨2, h⟩ : Fin 7).val then 1 else 0) < (if p.v2 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨2, h⟩ : Fin 7).val = p.v2 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨3, h⟩ =>
    have hs : (if p.v3 < p.get (⟨3, h⟩ : Fin 7).val then 1 else 0) < (if p.v3 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨3, h⟩ : Fin 7).val = p.v3 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨4, h⟩ =>
    have hs : (if p.v4 < p.get (⟨4, h⟩ : Fin 7).val then 1 else 0) < (if p.v4 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨4, h⟩ : Fin 7).val = p.v4 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨5, h⟩ =>
    have hs : (if p.v5 < p.get (⟨5, h⟩ : Fin 7).val then 1 else 0) < (if p.v5 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨5, h⟩ : Fin 7).val = p.v5 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega
  | ⟨6, h⟩ =>
    have hs : (if p.v6 < p.get (⟨6, h⟩ : Fin 7).val then 1 else 0) < (if p.v6 < p.get b.val then 1 else 0) := by
      have ha : p.get (⟨6, h⟩ : Fin 7).val = p.v6 := rfl
      rw [ha] at hlt ⊢; simp [hlt]
    omega

theorem rankInP7_lt_iff (p : P7) (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val)
    (a b : Fin 7) :
    rankInP7 p (p.get a.val) < rankInP7 p (p.get b.val) ↔ p.get a.val < p.get b.val := by
  constructor
  · intro hlt
    by_cases hab : p.get a.val < p.get b.val
    · exact hab
    · by_cases heq : a = b
      · subst heq; omega
      · have hgt : p.get b.val < p.get a.val := by
          have := hdist a b heq; omega
        have := rankInP7_lt_of_lt p b a hgt
        omega
  · exact rankInP7_lt_of_lt p a b

/-- Construct the induced `Perm 7` of `σ : Perm n` on any 7 pairwise distinct indices. -/
def subPerm7 {n : Nat} (σ : Perm n) (i0 i1 i2 i3 i4 i5 i6 : Fin n)
    (hd : allDistinct7 i0 i1 i2 i3 i4 i5 i6) : Perm 7 :=
  let p := subRawP7 σ i0 i1 i2 i3 i4 i5 i6
  { val := fun a => ⟨rankInP7 p (p.get a.val), rankInP7_lt_7 p a⟩
    inj := fun a b heq => by
      have hv : rankInP7 p (p.get a.val) = rankInP7 p (p.get b.val) := congrArg Fin.val heq
      by_cases hab : a = b
      · exact hab
      · exfalso
        have hne : p.get a.val ≠ p.get b.val := by
          have hf : ∀ u v : Fin 7, u ≠ v → p.get u.val ≠ p.get v.val := by
            intro u v huv
            have hidx : ∀ x y : Fin n, x ≠ y → (σ.val x).val ≠ (σ.val y).val :=
              fun x y hxy h => hxy (σ.inj x y (Fin.ext h))
            match u, v with
            | ⟨0, _⟩, ⟨1, _⟩ => exact hidx _ _ hd.1
            | ⟨0, _⟩, ⟨2, _⟩ => exact hidx _ _ hd.2.1
            | ⟨0, _⟩, ⟨3, _⟩ => exact hidx _ _ hd.2.2.1
            | ⟨0, _⟩, ⟨4, _⟩ => exact hidx _ _ hd.2.2.2.1
            | ⟨0, _⟩, ⟨5, _⟩ => exact hidx _ _ hd.2.2.2.2.1
            | ⟨0, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.1
            | ⟨1, _⟩, ⟨2, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.1
            | ⟨1, _⟩, ⟨3, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.1
            | ⟨1, _⟩, ⟨4, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.1
            | ⟨1, _⟩, ⟨5, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.1
            | ⟨1, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.1
            | ⟨2, _⟩, ⟨3, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨2, _⟩, ⟨4, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨2, _⟩, ⟨5, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨2, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨3, _⟩, ⟨4, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨3, _⟩, ⟨5, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨3, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨4, _⟩, ⟨5, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨4, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | ⟨5, _⟩, ⟨6, _⟩ => exact hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            | ⟨1, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.1)
            | ⟨2, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.2.1)
            | ⟨3, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.1)
            | ⟨4, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.1)
            | ⟨5, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.1)
            | ⟨6, _⟩, ⟨0, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.1)
            | ⟨2, _⟩, ⟨1, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.1)
            | ⟨3, _⟩, ⟨1, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.1)
            | ⟨4, _⟩, ⟨1, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.1)
            | ⟨5, _⟩, ⟨1, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.1)
            | ⟨6, _⟩, ⟨1, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨3, _⟩, ⟨2, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨4, _⟩, ⟨2, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨5, _⟩, ⟨2, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨6, _⟩, ⟨2, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨4, _⟩, ⟨3, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨5, _⟩, ⟨3, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨6, _⟩, ⟨3, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨5, _⟩, ⟨4, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨6, _⟩, ⟨4, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            | ⟨6, _⟩, ⟨5, _⟩ => exact Ne.symm (hidx _ _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
            | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ => exact absurd rfl huv
          exact hf a b hab
        by_cases hlt : p.get a.val < p.get b.val
        · have := rankInP7_lt_of_lt p a b hlt; omega
        · have := rankInP7_lt_of_lt p b a (by omega); omega }

theorem permToP7_subPerm7 {n : Nat} (σ : Perm n) (i0 i1 i2 i3 i4 i5 i6 : Fin n)
    (hd : allDistinct7 i0 i1 i2 i3 i4 i5 i6) :
    permToP7 (subPerm7 σ i0 i1 i2 i3 i4 i5 i6 hd) = standardizeP7 (subRawP7 σ i0 i1 i2 i3 i4 i5 i6) := rfl

theorem allDistinct7_of_inc {n : Nat} {i0 i1 i2 i3 i4 i5 i6 : Fin n}
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) (h23 : i2.val < i3.val)
    (h34 : i3.val < i4.val) (h45 : i4.val < i5.val) (h56 : i5.val < i6.val) :
    allDistinct7 i0 i1 i2 i3 i4 i5 i6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; omega)

/-- Any comparison-only function on `P7` agrees on `p` and `standardizeP7 p` when `p` has distinct entries. -/
theorem lt1_standardizeP7 (p : P7) (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val)
    (a b : Fin 7) :
    lt1 ((standardizeP7 p).get a.val) ((standardizeP7 p).get b.val) = lt1 (p.get a.val) (p.get b.val) := by
  have hget : ∀ k : Fin 7, (standardizeP7 p).get k.val = rankInP7 p (p.get k.val) := by
    intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
  rw [hget a, hget b]
  unfold lt1
  by_cases h : p.get b.val < p.get a.val
  · have h' : rankInP7 p (p.get b.val) < rankInP7 p (p.get a.val) := (rankInP7_lt_iff p hdist b a).mpr h
    simp [h, h']
  · have h' : ¬ (rankInP7 p (p.get b.val) < rankInP7 p (p.get a.val)) :=
      fun hc => h ((rankInP7_lt_iff p hdist b a).mp hc)
    simp [h, h']

-- ============================================================================
-- 3. Universal 7-Tuple Sorting Bijection (`sumDistinct7_eq_sumInc7`)
-- ============================================================================

/-- Helper: pick element `k ∈ 0..6` from 7 arguments. -/
def pick7 {α : Type} (w0 w1 w2 w3 w4 w5 w6 : α) : Nat → α
  | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | _ => w6

/-- Sum of `f` over a `List α`. -/
def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumListInt_eq_rec {α : Type} (l : List α) (f : α → Int) :
    sumListInt l f = l.foldr (fun x acc => f x + acc) 0 := by
  unfold sumListInt
  suffices ∀ (init : Int) (xs : List α),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldr (fun x acc => f x + acc) 0 by
    have := this 0 l; omega
  intro init xs
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih (init + f a)]
    omega

theorem sumListInt_cons {α : Type} (a : α) (tl : List α) (f : α → Int) :
    sumListInt (a :: tl) f = f a + sumListInt tl f := by
  rw [sumListInt_eq_rec, sumListInt_eq_rec]; rfl

theorem sumListInt_nil {α : Type} (f : α → Int) : sumListInt ([] : List α) f = 0 := rfl

theorem sumListInt_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [sumListInt_cons, sumListInt_cons, h a (List.Mem.head _),
        ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [sumListInt_cons, sumListInt_cons, sumListInt_cons, ih]; omega

theorem sumListInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumListInt l (fun x => c * f x) = c * sumListInt l f := by
  induction l with
  | nil => simp [sumListInt_nil]
  | cons a tl ih =>
    rw [sumListInt_cons, sumListInt_cons, ih, Int.mul_add]

/-- If `l` has no duplicates and `a ∈ l`, then summing `if x = a then c else 0` over `l` equals `c`. -/
def listNodup {α : Type} : List α → Prop
  | [] => True
  | a :: tl => a ∉ tl ∧ listNodup tl

theorem sumListInt_single_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α) (c : Int), listNodup l → a ∈ l →
      sumListInt l (fun x => if x = a then c else 0) = c
  | [], _, _, _, hm => by cases hm
  | b :: tl, a, c, ⟨hnb, hnd⟩, hm => by
    rw [sumListInt_cons]
    by_cases hba : b = a
    · subst hba
      have h0 : sumListInt tl (fun x => if x = b then c else 0) = 0 := by
        clear hm
        induction tl with
        | nil => rfl
        | cons u us ih =>
          rw [sumListInt_cons]
          have hne : u ≠ b := fun h => hnb (h ▸ List.Mem.head _)
          have hnb' : b ∉ us := fun h => hnb (List.Mem.tail _ h)
          have hif : (if u = b then c else 0) = 0 := by split <;> first | contradiction | rfl
          rw [hif, ih hnb' hnd.2]
          omega
      have hif : (if b = b then c else 0) = c := by split <;> first | rfl | contradiction
      rw [hif, h0]; omega
    · have hif : (if b = a then c else 0) = 0 := by split <;> first | contradiction | rfl
      rw [hif]
      cases hm with
      | head => exact absurd rfl hba
      | tail _ htl =>
        rw [sumListInt_single_nodup tl a c hnd htl]; omega

theorem sumListInt_swap_sumInt {α : Type} (l : List α) (n : Nat) (f : α → Fin n → Int) :
    sumListInt l (fun x => sumInt n (fun i => f x i)) =
    sumInt n (fun i => sumListInt l (fun x => f x i)) := by
  induction l with
  | nil => simp [sumListInt_nil, sumInt_zero]
  | cons a tl ih =>
    rw [sumListInt_cons, ih]
    simp only [sumListInt_cons]
    rw [sumInt_add]

theorem sumListInt_const {α : Type} (l : List α) (c : Int) :
    sumListInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumListInt_nil]
  | cons a tl ih =>
    rw [sumListInt_cons, ih]
    simp only [List.length_cons]
    have h : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]; omega

/-- Self-contained consecutive integer list `[k, k+1, ..., k+m-1]`. -/
private def seqFrom (k : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => k :: seqFrom (k + 1) m

private theorem mem_seqFrom_ge : ∀ (k m x : Nat), x ∈ seqFrom k m → k ≤ x
  | _, 0, _, h => by cases h
  | k, m + 1, x, h => by
    cases h with
    | head => exact Nat.le_refl k
    | tail _ htl => have := mem_seqFrom_ge (k + 1) m x htl; omega

private theorem listNodup_of_map_eq_seqFrom {α : Type} (f : α → Nat) :
    ∀ (k : Nat) (l : List α), l.map f = seqFrom k l.length → listNodup l
  | _, [], _ => trivial
  | k, a :: tl, h => by
    simp only [List.map_cons, List.length_cons, seqFrom] at h
    injection h with hfa htl
    constructor
    · intro hmem
      have hfmem : f a ∈ tl.map f := List.mem_map.mpr ⟨a, hmem, rfl⟩
      rw [htl] at hfmem
      have := mem_seqFrom_ge (k + 1) tl.length (f a) hfmem
      omega
    · exact listNodup_of_map_eq_seqFrom f (k + 1) tl htl

/-- All 5,040 permutations of `0..6` as `P7`s (reusing `allPerms7Lists`). -/
def allPerms7P7 : List P7 := allPerms7Lists.map listToP7

theorem allPerms7P7_len : allPerms7P7.length = 5040 := by decide +kernel

private def checkAllPerms7Valid : Bool :=
  allPerms7P7.map lehmer7 == seqFrom 0 5040

theorem allPerms7P7_lehmer_eq_range : checkAllPerms7Valid = true := by decide +kernel

theorem allPerms7P7_nodup : listNodup allPerms7P7 := by
  have h : allPerms7P7.map lehmer7 = seqFrom 0 5040 := eq_of_beq allPerms7P7_lehmer_eq_range
  rw [← allPerms7P7_len] at h
  exact listNodup_of_map_eq_seqFrom lehmer7 0 allPerms7P7 h

theorem permToP7_mem_allPerms7P7 (H : Perm 7) : permToP7 H ∈ allPerms7P7 := by
  unfold allPerms7P7
  exact List.mem_map.mpr ⟨_, perm7_mem_allPerms7Lists H, rfl⟩

theorem allPerms7P7_std : allPerms7P7.all (fun q => standardizeP7 q == q) = true := by decide +kernel

/-- Every `π ∈ allPerms7P7` is a valid permutation of `0..6` (all 7 entries distinct and `< 7`). -/
def isPerm7P7 (π : P7) : Bool :=
  decide (π.v0 < 7 ∧ π.v1 < 7 ∧ π.v2 < 7 ∧ π.v3 < 7 ∧ π.v4 < 7 ∧ π.v5 < 7 ∧ π.v6 < 7 ∧
    π.v0 ≠ π.v1 ∧ π.v0 ≠ π.v2 ∧ π.v0 ≠ π.v3 ∧ π.v0 ≠ π.v4 ∧ π.v0 ≠ π.v5 ∧ π.v0 ≠ π.v6 ∧
    π.v1 ≠ π.v2 ∧ π.v1 ≠ π.v3 ∧ π.v1 ≠ π.v4 ∧ π.v1 ≠ π.v5 ∧ π.v1 ≠ π.v6 ∧
    π.v2 ≠ π.v3 ∧ π.v2 ≠ π.v4 ∧ π.v2 ≠ π.v5 ∧ π.v2 ≠ π.v6 ∧
    π.v3 ≠ π.v4 ∧ π.v3 ≠ π.v5 ∧ π.v3 ≠ π.v6 ∧
    π.v4 ≠ π.v5 ∧ π.v4 ≠ π.v6 ∧ π.v5 ≠ π.v6)

theorem allPerms7P7_valid : allPerms7P7.all isPerm7P7 = true := by decide +kernel

/-- **Universal 7-Tuple Sorting Bijection (`sumDistinct7_eq_sumInc7`)**:
    Summing ANY `G` over all pairwise-distinct 7-tuples `(x0..x6) ∈ (Fin n)^7`
    equals summing `∑_{π ∈ S_7} G(w_{π 0}, ..., w_{π 6})` over all strictly increasing
    7-tuples `w0 < ... < w6`! -/
theorem sumDistinct7_eq_sumInc7 {n : Nat}
    (G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDistinct7 n G =
    sumInc7 n fun w0 w1 w2 w3 w4 w5 w6 =>
      sumListInt allPerms7P7 fun π =>
        G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) := by
  -- For every `(w0 < ... < w6)` and `π ∈ allPerms7P7`, `(w_{π 0}, ..., w_{π 6})` is distinct!
  -- Expand each RHS term via 7-fold `sumInt_single` into `sumDistinct7`, then swap sums!
  have hRHS_expand :
      ∀ (w0 w1 w2 w3 w4 w5 w6 : Fin n),
        w0.val < w1.val → w1.val < w2.val → w2.val < w3.val →
        w3.val < w4.val → w4.val < w5.val → w5.val < w6.val →
        ∀ π ∈ allPerms7P7,
          G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
          sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
          sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 =>
            if x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
               x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
               x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
               x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
               x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
               x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
               x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
            then G x0 x1 x2 x3 x4 x5 x6 else 0 := by
    intro w0 w1 w2 w3 w4 w5 w6 _ _ _ _ _ _ π _
    let a0 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v0
    let a1 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v1
    let a2 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v2
    let a3 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v3
    let a4 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v4
    let a5 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v5
    let a6 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
    -- Collapse the 7 nested `sumInt`s using `sumInt_single`!
    have hstep : ∀ (f : Fin n → Int) (a : Fin n),
        (sumInt n fun x => if x = a then f x else 0) = f a := by
      intro f a
      have hc : (sumInt n fun x => if x = a then f x else 0) =
                (sumInt n fun x => if x = a then f a else 0) := by
        apply sumInt_congr; intro x; by_cases hx : x = a
        · subst hx; simp
        · simp [hx]
      rw [hc, sumInt_single]
    -- Apply iteratively from x0 down to x6
    have s0 : (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
               sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 =>
                 if x0 = a0 ∧ x1 = a1 ∧ x2 = a2 ∧ x3 = a3 ∧ x4 = a4 ∧ x5 = a5 ∧ x6 = a6
                 then G x0 x1 x2 x3 x4 x5 x6 else 0) =
              (sumInt n fun x0 => if x0 = a0 then
               sumInt n fun x1 => if x1 = a1 then
               sumInt n fun x2 => if x2 = a2 then
               sumInt n fun x3 => if x3 = a3 then
               sumInt n fun x4 => if x4 = a4 then
               sumInt n fun x5 => if x5 = a5 then
               sumInt n fun x6 => if x6 = a6 then G x0 x1 x2 x3 x4 x5 x6 else 0
               else 0 else 0 else 0 else 0 else 0 else 0) := by
      apply sumInt_congr; intro x0
      by_cases h0 : x0 = a0
      · rw [if_pos h0]; apply sumInt_congr; intro x1
        by_cases h1 : x1 = a1
        · rw [if_pos h1]; apply sumInt_congr; intro x2
          by_cases h2 : x2 = a2
          · rw [if_pos h2]; apply sumInt_congr; intro x3
            by_cases h3 : x3 = a3
            · rw [if_pos h3]; apply sumInt_congr; intro x4
              by_cases h4 : x4 = a4
              · rw [if_pos h4]; apply sumInt_congr; intro x5
                by_cases h5 : x5 = a5
                · rw [if_pos h5]; apply sumInt_congr; intro x6
                  simp [h0, h1, h2, h3, h4, h5]
                · rw [if_neg h5]; rw [sumInt_congr (g := fun _ => 0) (fun x6 => by simp [h5]), sumInt_zero]
              · rw [if_neg h4]; simp [h4, sumInt_zero]
            · rw [if_neg h3]; simp [h3, sumInt_zero]
          · rw [if_neg h2]; simp [h2, sumInt_zero]
        · rw [if_neg h1]; simp [h1, sumInt_zero]
      · rw [if_neg h0]; simp [h0, sumInt_zero]
    rw [s0, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  -- Now swap the 7 `w`-sums + `π`-sum inside the 7 `x`-sums!
  -- Actually even cleaner: for each fixed `(x0..x6)`, show
  --   `sumInc7 w (sumListInt π (if x = w_π then G x else 0)) = if allDistinct7 x then G x else 0`!
  symm
  rw [sumInc7_congr fun w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56 =>
        sumListInt_congr allPerms7P7 (hRHS_expand w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56)]
  -- Swap `sumInc7` + `sumListInt` with the 7 inner `sumInt`s (each `sumListInt_swap_sumInt` + `sumInt_swap`)!
  unfold sumInc7
  -- Pull `sumListInt` inside the 7 `x`-sums first, then swap `w0..w6` with `x0..x6`!
  have pull_list : ∀ (w0 w1 w2 w3 w4 w5 w6 : Fin n),
      (sumListInt allPerms7P7 fun π =>
        sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
        sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 =>
          if x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧ x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
             x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧ x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
             x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧ x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
             x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
          then G x0 x1 x2 x3 x4 x5 x6 else 0) =
      (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
       sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 =>
         sumListInt allPerms7P7 fun π =>
          if x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧ x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
             x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧ x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
             x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧ x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
             x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
          then G x0 x1 x2 x3 x4 x5 x6 else 0) := by
    intro w0 w1 w2 w3 w4 w5 w6
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x0
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x1
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x2
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x3
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x4
    rw [sumListInt_swap_sumInt]; apply sumInt_congr; intro x5
    rw [sumListInt_swap_sumInt]
  have push_if : ∀ (P : Prop) [Decidable P] (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int),
      (if P then (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
                  sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 => F x0 x1 x2 x3 x4 x5 x6)
       else 0) =
      (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
       sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 => if P then F x0 x1 x2 x3 x4 x5 x6 else 0) := by
    intro P _ F
    by_cases hP : P
    · simp [hP]
    · simp [hP, sumInt_zero]
  -- Swap helper for 1 outer `sumInt` and 7 inner `sumInt`s
  have swap1_7 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int),
      (sumInt n fun w => sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
       sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 => F w x0 x1 x2 x3 x4 x5 x6) =
      (sumInt n fun x0 => sumInt n fun x1 => sumInt n fun x2 => sumInt n fun x3 =>
       sumInt n fun x4 => sumInt n fun x5 => sumInt n fun x6 => sumInt n fun w => F w x0 x1 x2 x3 x4 x5 x6) := by
    intro F
    rw [sumInt_swap]; apply sumInt_congr; intro x0
    rw [sumInt_swap]; apply sumInt_congr; intro x1
    rw [sumInt_swap]; apply sumInt_congr; intro x2
    rw [sumInt_swap]; apply sumInt_congr; intro x3
    rw [sumInt_swap]; apply sumInt_congr; intro x4
    rw [sumInt_swap]; apply sumInt_congr; intro x5
    rw [sumInt_swap]
  -- Apply `pull_list`, `push_if`, and 7 explicit `swap1_7` rewrites (no `simp` loop!)
  simp only [pull_list, push_if]
  rw [sumInt_congr fun w0 => sumInt_congr fun w1 => sumInt_congr fun w2 =>
      sumInt_congr fun w3 => sumInt_congr fun w4 => sumInt_congr fun w5 => swap1_7 _]
  rw [sumInt_congr fun w0 => sumInt_congr fun w1 => sumInt_congr fun w2 =>
      sumInt_congr fun w3 => sumInt_congr fun w4 => swap1_7 _]
  rw [sumInt_congr fun w0 => sumInt_congr fun w1 => sumInt_congr fun w2 =>
      sumInt_congr fun w3 => swap1_7 _]
  rw [sumInt_congr fun w0 => sumInt_congr fun w1 => sumInt_congr fun w2 => swap1_7 _]
  rw [sumInt_congr fun w0 => sumInt_congr fun w1 => swap1_7 _]
  rw [sumInt_congr fun w0 => swap1_7 _]
  rw [swap1_7]
  -- Now compare integrand for each fixed `(x0..x6)`!
  unfold sumDistinct7
  apply sumInt_congr; intro x0; apply sumInt_congr; intro x1; apply sumInt_congr; intro x2
  apply sumInt_congr; intro x3; apply sumInt_congr; intro x4; apply sumInt_congr; intro x5
  apply sumInt_congr; intro x6
  by_cases hd : allDistinct7 x0 x1 x2 x3 x4 x5 x6
  · rw [if_pos hd]
    -- Construct the UNIQUE `(w0 < ... < w6, π)` matching `(x0..x6)` via `subPerm7 (idPerm n)`!
    let rPerm : Perm 7 := subPerm7 (idPerm n) x0 x1 x2 x3 x4 x5 x6 hd
    let sPerm : Perm 7 := invPerm rPerm
    let xs := pick7 x0 x1 x2 x3 x4 x5 x6
    let u0 := xs (sPerm.val 0).val
    let u1 := xs (sPerm.val 1).val
    let u2 := xs (sPerm.val 2).val
    let u3 := xs (sPerm.val 3).val
    let u4 := xs (sPerm.val 4).val
    let u5 := xs (sPerm.val 5).val
    let u6 := xs (sPerm.val 6).val
    let π0 : P7 := permToP7 rPerm
    -- Show `u0 < u1 < ... < u6` using `rankInP7_lt_iff`!
    have hpx_get : ∀ k : Fin 7, (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val = (xs k.val).val := by
      intro k; match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
    have hdist_p : ∀ i j : Fin 7, i ≠ j →
        (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get i.val ≠
        (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get j.val := by
      intro i j hij h
      have h1 : (rPerm.val i).val = (rPerm.val j).val := by
        dsimp [rPerm, subPerm7]; rw [h]
      exact hij (rPerm.inj i j (Fin.ext h1))
    have hult : ∀ a b : Fin 7, a.val < b.val → (xs (sPerm.val a).val).val < (xs (sPerm.val b).val).val := by
      intro a b hab
      rw [← hpx_get (sPerm.val a), ← hpx_get (sPerm.val b),
          ← rankInP7_lt_iff _ hdist_p (sPerm.val a) (sPerm.val b)]
      have hra : (rPerm.val (sPerm.val a)).val = a.val := congrArg Fin.val (rPerm.val_invPerm a)
      have hrb : (rPerm.val (sPerm.val b)).val = b.val := congrArg Fin.val (rPerm.val_invPerm b)
      dsimp [rPerm, subPerm7] at hra hrb
      omega
    have hu_inc : u0.val < u1.val ∧ u1.val < u2.val ∧ u2.val < u3.val ∧
                  u3.val < u4.val ∧ u4.val < u5.val ∧ u5.val < u6.val :=
      ⟨hult 0 1 (by decide), hult 1 2 (by decide), hult 2 3 (by decide),
       hult 3 4 (by decide), hult 4 5 (by decide), hult 5 6 (by decide)⟩
    have hpick_u : ∀ k : Fin 7, pick7 u0 u1 u2 u3 u4 u5 u6 k.val = xs (sPerm.val k).val := by
      intro k; match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
    have hmatch_k : ∀ k : Fin 7, pick7 u0 u1 u2 u3 u4 u5 u6 (rPerm.val k).val = xs k.val := by
      intro k; rw [hpick_u (rPerm.val k), rPerm.invPerm_val k]
    -- Show any `(w0 < ... < w6, π ∈ allPerms7P7)` matching `(x0..x6)` MUST equal `(u0..u6, π0)`!
    have huniq : ∀ (w0 w1 w2 w3 w4 w5 w6 : Fin n) (π : P7),
        w0.val < w1.val → w1.val < w2.val → w2.val < w3.val →
        w3.val < w4.val → w4.val < w5.val → w5.val < w6.val →
        π ∈ allPerms7P7 →
        x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 →
        x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 →
        x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 →
        x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 →
        x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 →
        x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 →
        x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 →
        w0 = u0 ∧ w1 = u1 ∧ w2 = u2 ∧ w3 = u3 ∧ w4 = u4 ∧ w5 = u5 ∧ w6 = u6 ∧ π = π0 := by
      intro w0 w1 w2 w3 w4 w5 w6 π h01 h12 h23 h34 h45 h56 hπmem e0 e1 e2 e3 e4 e5 e6
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπmem)
      -- First prove `π = π0` because `w0 < ... < w6` implies rank of `w_{π k}` is `π k`!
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
      have hπ_lt : ∀ k : Fin 7, π.get k.val < 7 := by
        intro k; match k with
        | ⟨0, _⟩ => exact hval.1
        | ⟨1, _⟩ => exact hval.2.1
        | ⟨2, _⟩ => exact hval.2.2.1
        | ⟨3, _⟩ => exact hval.2.2.2.1
        | ⟨4, _⟩ => exact hval.2.2.2.2.1
        | ⟨5, _⟩ => exact hval.2.2.2.2.2.1
        | ⟨6, _⟩ => exact hval.2.2.2.2.2.2.1
      have hlt_eq : ∀ a b : Fin 7, lt1 (xs a.val).val (xs b.val).val = lt1 (π.get a.val) (π.get b.val) := by
        intro a b
        have heq_a : xs a.val = pick7 w0 w1 w2 w3 w4 w5 w6 (π.get a.val) := by
          match a with
          | ⟨0, _⟩ => exact e0 | ⟨1, _⟩ => exact e1 | ⟨2, _⟩ => exact e2 | ⟨3, _⟩ => exact e3
          | ⟨4, _⟩ => exact e4 | ⟨5, _⟩ => exact e5 | ⟨6, _⟩ => exact e6
        have heq_b : xs b.val = pick7 w0 w1 w2 w3 w4 w5 w6 (π.get b.val) := by
          match b with
          | ⟨0, _⟩ => exact e0 | ⟨1, _⟩ => exact e1 | ⟨2, _⟩ => exact e2 | ⟨3, _⟩ => exact e3
          | ⟨4, _⟩ => exact e4 | ⟨5, _⟩ => exact e5 | ⟨6, _⟩ => exact e6
        rw [heq_a, heq_b]
        unfold lt1
        have hiff := hpw_lt (π.get b.val) (π.get a.val) (hπ_lt b) (hπ_lt a)
        by_cases h : π.get b.val < π.get a.val
        · have h' := hiff.mpr h
          simp [h, h']
        · have h' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 (π.get b.val)).val <
                      (pick7 w0 w1 w2 w3 w4 w5 w6 (π.get a.val)).val) :=
            fun hc => h (hiff.mp hc)
          simp [h, h']
      have hrank_π : ∀ k : Fin 7, rankInP7 π (π.get k.val) = π.get k.val := by
        have hstd : standardizeP7 π = π := eq_of_beq ((List.all_eq_true.mp allPerms7P7_std) π hπmem)
        intro k
        match k with
        | ⟨0, _⟩ => exact congrArg P7.v0 hstd
        | ⟨1, _⟩ => exact congrArg P7.v1 hstd
        | ⟨2, _⟩ => exact congrArg P7.v2 hstd
        | ⟨3, _⟩ => exact congrArg P7.v3 hstd
        | ⟨4, _⟩ => exact congrArg P7.v4 hstd
        | ⟨5, _⟩ => exact congrArg P7.v5 hstd
        | ⟨6, _⟩ => exact congrArg P7.v6 hstd
      have hπ_eq_k : ∀ k : Fin 7, π.get k.val = (rPerm.val k).val := by
        intro k
        rw [← hrank_π k]
        have h0 : lt1 (π.get k.val) (π.get 0) = lt1 (xs k.val).val (xs 0).val := (hlt_eq k 0).symm
        have h1 : lt1 (π.get k.val) (π.get 1) = lt1 (xs k.val).val (xs 1).val := (hlt_eq k 1).symm
        have h2 : lt1 (π.get k.val) (π.get 2) = lt1 (xs k.val).val (xs 2).val := (hlt_eq k 2).symm
        have h3 : lt1 (π.get k.val) (π.get 3) = lt1 (xs k.val).val (xs 3).val := (hlt_eq k 3).symm
        have h4 : lt1 (π.get k.val) (π.get 4) = lt1 (xs k.val).val (xs 4).val := (hlt_eq k 4).symm
        have h5 : lt1 (π.get k.val) (π.get 5) = lt1 (xs k.val).val (xs 5).val := (hlt_eq k 5).symm
        have h6 : lt1 (π.get k.val) (π.get 6) = lt1 (xs k.val).val (xs 6).val := (hlt_eq k 6).symm
        change lt1 (π.get k.val) (π.get 0) + lt1 (π.get k.val) (π.get 1) +
               lt1 (π.get k.val) (π.get 2) + lt1 (π.get k.val) (π.get 3) +
               lt1 (π.get k.val) (π.get 4) + lt1 (π.get k.val) (π.get 5) +
               lt1 (π.get k.val) (π.get 6) =
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 0).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 1).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 2).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 3).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 4).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 5).val +
               lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 6).val
        rw [hpx_get k, h0, h1, h2, h3, h4, h5, h6]
      have hπeq : π = π0 := by
        cases π with
        | mk a0 a1 a2 a3 a4 a5 a6 =>
          have h0 : a0 = (rPerm.val 0).val := hπ_eq_k 0
          have h1 : a1 = (rPerm.val 1).val := hπ_eq_k 1
          have h2 : a2 = (rPerm.val 2).val := hπ_eq_k 2
          have h3 : a3 = (rPerm.val 3).val := hπ_eq_k 3
          have h4 : a4 = (rPerm.val 4).val := hπ_eq_k 4
          have h5 : a5 = (rPerm.val 5).val := hπ_eq_k 5
          have h6 : a6 = (rPerm.val 6).val := hπ_eq_k 6
          dsimp [π0, permToP7]
          rw [h0, h1, h2, h3, h4, h5, h6]
      subst hπeq
      -- Now recover `w_j = u_j` from `xs k = pick7 w0..w6 (rPerm k)` at `k = sPerm j`!
      have hwu : ∀ j : Fin 7, pick7 w0 w1 w2 w3 w4 w5 w6 j.val = xs (sPerm.val j).val := by
        intro j
        have hk : ∀ k : Fin 7, xs k.val = pick7 w0 w1 w2 w3 w4 w5 w6 (rPerm.val k).val := by
          intro k; match k with
          | ⟨0, _⟩ => exact e0 | ⟨1, _⟩ => exact e1 | ⟨2, _⟩ => exact e2 | ⟨3, _⟩ => exact e3
          | ⟨4, _⟩ => exact e4 | ⟨5, _⟩ => exact e5 | ⟨6, _⟩ => exact e6
        have h1 := hk (sPerm.val j)
        rw [rPerm.val_invPerm j] at h1
        exact h1.symm
      exact ⟨hwu 0, hwu 1, hwu 2, hwu 3, hwu 4, hwu 5, hwu 6, rfl⟩
    -- Collapse all 7 `w`-sums and the `π`-sum to the unique hit `(u0..u6, π0)`!
    have hcollapse :
        (sumInt n fun w0 => sumInt n fun w1 => sumInt n fun w2 => sumInt n fun w3 =>
         sumInt n fun w4 => sumInt n fun w5 => sumInt n fun w6 =>
           if w0.val < w1.val ∧ w1.val < w2.val ∧ w2.val < w3.val ∧
              w3.val < w4.val ∧ w4.val < w5.val ∧ w5.val < w6.val
           then sumListInt allPerms7P7 fun π =>
             if x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧ x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧ x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
                x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧ x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
                x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
             then G x0 x1 x2 x3 x4 x5 x6 else 0
           else 0) =
        (sumInt n fun w0 => sumInt n fun w1 => sumInt n fun w2 => sumInt n fun w3 =>
         sumInt n fun w4 => sumInt n fun w5 => sumInt n fun w6 =>
           if w0 = u0 ∧ w1 = u1 ∧ w2 = u2 ∧ w3 = u3 ∧ w4 = u4 ∧ w5 = u5 ∧ w6 = u6 then
             sumListInt allPerms7P7 fun π => if π = π0 then G x0 x1 x2 x3 x4 x5 x6 else 0
           else 0) := by
      apply sumInt_congr; intro w0; apply sumInt_congr; intro w1; apply sumInt_congr; intro w2
      apply sumInt_congr; intro w3; apply sumInt_congr; intro w4; apply sumInt_congr; intro w5
      apply sumInt_congr; intro w6
      by_cases hw : w0 = u0 ∧ w1 = u1 ∧ w2 = u2 ∧ w3 = u3 ∧ w4 = u4 ∧ w5 = u5 ∧ w6 = u6
      · rw [if_pos hw]
        let ⟨ew0, ew1, ew2, ew3, ew4, ew5, ew6⟩ := hw
        subst ew0 ew1 ew2 ew3 ew4 ew5 ew6
        rw [if_pos hu_inc]
        apply sumListInt_congr allPerms7P7; intro π hπmem
        by_cases hπ : π = π0
        · subst hπ
          have hall : x0 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v0 ∧
              x1 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v1 ∧
              x2 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v2 ∧
              x3 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v3 ∧
              x4 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v4 ∧
              x5 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v5 ∧
              x6 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v6 :=
            ⟨(hmatch_k 0).symm, (hmatch_k 1).symm, (hmatch_k 2).symm, (hmatch_k 3).symm,
             (hmatch_k 4).symm, (hmatch_k 5).symm, (hmatch_k 6).symm⟩
          have hl : (if x0 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v0 ∧ x1 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v1 ∧
              x2 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v2 ∧ x3 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v3 ∧
              x4 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v4 ∧ x5 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v5 ∧
              x6 = pick7 u0 u1 u2 u3 u4 u5 u6 π0.v6
              then G x0 x1 x2 x3 x4 x5 x6 else 0) = G x0 x1 x2 x3 x4 x5 x6 := by
            split <;> first | rfl | contradiction
          have hr : (if π0 = π0 then G x0 x1 x2 x3 x4 x5 x6 else 0) = G x0 x1 x2 x3 x4 x5 x6 := by
            split
            · rfl
            · rename_i hne; exact absurd rfl hne
          rw [hl, hr]
        · rw [if_neg hπ, if_neg]
          intro hc
          have := huniq u0 u1 u2 u3 u4 u5 u6 π hu_inc.1 hu_inc.2.1 hu_inc.2.2.1 hu_inc.2.2.2.1
            hu_inc.2.2.2.2.1 hu_inc.2.2.2.2.2 hπmem hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2
          exact hπ this.2.2.2.2.2.2.2
      · rw [if_neg hw]
        split
        · rename_i hinc
          rw [sumListInt_congr allPerms7P7 (g := fun _ => 0)]
          · rw [sumListInt_const]; omega
          · intro π hπmem
            rw [if_neg]
            intro hc
            have := huniq w0 w1 w2 w3 w4 w5 w6 π hinc.1 hinc.2.1 hinc.2.2.1 hinc.2.2.2.1
              hinc.2.2.2.2.1 hinc.2.2.2.2.2 hπmem hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2
            exact hw ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
        · rfl
    rw [hcollapse]
    have hπsum : (sumListInt allPerms7P7 fun π => if π = π0 then G x0 x1 x2 x3 x4 x5 x6 else 0) =
                 G x0 x1 x2 x3 x4 x5 x6 :=
      sumListInt_single_nodup allPerms7P7 π0 _ allPerms7P7_nodup (permToP7_mem_allPerms7P7 rPerm)
    simp only [hπsum]
    have h7s : ∀ (c : Int),
        (sumInt n fun w0 => sumInt n fun w1 => sumInt n fun w2 => sumInt n fun w3 =>
         sumInt n fun w4 => sumInt n fun w5 => sumInt n fun w6 =>
           if w0 = u0 ∧ w1 = u1 ∧ w2 = u2 ∧ w3 = u3 ∧ w4 = u4 ∧ w5 = u5 ∧ w6 = u6 then c else 0) = c := by
      intro c
      have s0 : (sumInt n fun w0 => sumInt n fun w1 => sumInt n fun w2 => sumInt n fun w3 =>
                 sumInt n fun w4 => sumInt n fun w5 => sumInt n fun w6 =>
                   if w0 = u0 ∧ w1 = u1 ∧ w2 = u2 ∧ w3 = u3 ∧ w4 = u4 ∧ w5 = u5 ∧ w6 = u6 then c else 0) =
                (sumInt n fun w0 => if w0 = u0 then
                 sumInt n fun w1 => if w1 = u1 then
                 sumInt n fun w2 => if w2 = u2 then
                 sumInt n fun w3 => if w3 = u3 then
                 sumInt n fun w4 => if w4 = u4 then
                 sumInt n fun w5 => if w5 = u5 then
                 sumInt n fun w6 => if w6 = u6 then c else 0
                 else 0 else 0 else 0 else 0 else 0 else 0) := by
        apply sumInt_congr; intro w0
        by_cases e0 : w0 = u0
        · rw [if_pos e0]; apply sumInt_congr; intro w1
          by_cases e1 : w1 = u1
          · rw [if_pos e1]; apply sumInt_congr; intro w2
            by_cases e2 : w2 = u2
            · rw [if_pos e2]; apply sumInt_congr; intro w3
              by_cases e3 : w3 = u3
              · rw [if_pos e3]; apply sumInt_congr; intro w4
                by_cases e4 : w4 = u4
                · rw [if_pos e4]; apply sumInt_congr; intro w5
                  by_cases e5 : w5 = u5
                  · rw [if_pos e5]; apply sumInt_congr; intro w6; simp [e0, e1, e2, e3, e4, e5]
                  · rw [if_neg e5]; simp [e5, sumInt_zero]
                · rw [if_neg e4]; simp [e4, sumInt_zero]
              · rw [if_neg e3]; simp [e3, sumInt_zero]
            · rw [if_neg e2]; simp [e2, sumInt_zero]
          · rw [if_neg e1]; simp [e1, sumInt_zero]
        · rw [if_neg e0]; simp [e0, sumInt_zero]
      rw [s0, sumInt_single, sumInt_single, sumInt_single, sumInt_single, sumInt_single, sumInt_single, sumInt_single]
    exact h7s (G x0 x1 x2 x3 x4 x5 x6)
  · rw [if_neg hd]
    -- If `¬ allDistinct7 x0..x6`, NO `(w0 < ... < w6, π ∈ allPerms7P7)` can match!
    have hzero : ∀ w0 w1 w2 w3 w4 w5 w6 : Fin n,
        (if w0.val < w1.val ∧ w1.val < w2.val ∧ w2.val < w3.val ∧
            w3.val < w4.val ∧ w4.val < w5.val ∧ w5.val < w6.val
         then sumListInt allPerms7P7 fun π =>
           if x0 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧ x1 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
              x2 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧ x3 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
              x4 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧ x5 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
              x6 = pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
           then G x0 x1 x2 x3 x4 x5 x6 else 0
         else 0) = 0 := by
      intro w0 w1 w2 w3 w4 w5 w6
      split
      · rename_i hinc
        rw [sumListInt_congr allPerms7P7 (g := fun _ => 0)]
        · rw [sumListInt_const]; omega
        · intro π hπmem
          rw [if_neg]
          intro hc
          have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπmem)
          have hpinj : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b →
              pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
            intro a b ha hb hab heq
            have h01 := hinc.1; have h12 := hinc.2.1; have h23 := hinc.2.2.1
            have h34 := hinc.2.2.2.1; have h45 := hinc.2.2.2.2.1; have h56 := hinc.2.2.2.2.2
            have hv := congrArg Fin.val heq
            match a, ha, b, hb with
            | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
            | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
            | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
            | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
            | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
            | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
            | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
              simp only [pick7] at hv; omega
          apply hd
          rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
          exact ⟨hpinj _ _ hval.1 hval.2.1 hval.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.1 hval.2.2.1 hval.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.1 hval.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.1 hval.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.1 hval.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.1 hval.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.1 hval.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.1 hval.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.1 hval.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.1 hval.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.2.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hpinj _ _ hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · rfl
    simp only [hzero, sumInt_zero]

end Perm2413Record
