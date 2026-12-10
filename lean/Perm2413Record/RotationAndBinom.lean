import Perm2413Record.DoubleCount

/-!
# `C_4` Rotation Invariance, Order-7 Averaging of `count2413`, and Exact Binomial Identities

100% pure Lean 4.36.0 core (zero Mathlib):
- Comparison-only invariance of `count2413P7`, `sos14Single`, `sos35Single`, `sos56Single`, `statSingle`
  under `standardizeP7`.
- `count2413_rot90`: `count2413 (rot90 σ) = count2413 σ`.
- `sumInc7_rot90`: `∑_{W inc 7} F(std(subRawP7 (rot90 σ) W)) = ∑_{W inc 7} F(rot90P7 (std(subRawP7 σ W)))`.
- `sumInc7_count2413`: `∑_{W inc 7} count2413P7 (subRawP7 σ W) = count2413 σ * countInc3 (n - 4)`.
- Exact binomial identities: `countInc3 m = choose3 m`, `countInc4 n = choose4 n`, and
  `35 * countInc7 n = choose4 n * choose3 (n - 4)`.
-/

namespace Perm2413Record

open Perm2413Record.Cert

-- ============================================================================
-- 1. Comparison-Only Invariance Under `standardizeP7`
-- ============================================================================

theorem is2413_of_lt_iff {a b c d a' b' c' d' : Nat}
    (hca : c' < a' ↔ c < a) (had : a' < d' ↔ a < d) (hdb : d' < b' ↔ d < b) :
    is2413 a' b' c' d' = is2413 a b c d := by
  unfold is2413
  have d1 : decide (c' < a') = decide (c < a) := by
    by_cases h : c < a
    · have h' := hca.mpr h; simp [h, h']
    · have h' : ¬(c' < a') := fun hc => h (hca.mp hc); simp [h, h']
  have d2 : decide (a' < d') = decide (a < d) := by
    by_cases h : a < d
    · have h' := had.mpr h; simp [h, h']
    · have h' : ¬(a' < d') := fun hc => h (had.mp hc); simp [h, h']
  have d3 : decide (d' < b') = decide (d < b) := by
    by_cases h : d < b
    · have h' := hdb.mpr h; simp [h, h']
    · have h' : ¬(d' < b') := fun hc => h (hdb.mp hc); simp [h, h']
  rw [d1, d2, d3]

theorem p7_lt_iff_of_standardize (p : P7) (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val)
    (a b : Nat) (ha : a < 7) (hb : b < 7) :
    (standardizeP7 p).get a < (standardizeP7 p).get b ↔ p.get a < p.get b := by
  have hget : ∀ k : Fin 7, (standardizeP7 p).get k.val = rankInP7 p (p.get k.val) := by
    intro k; match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
  have := rankInP7_lt_iff p hdist ⟨a, ha⟩ ⟨b, hb⟩
  simpa [hget ⟨a, ha⟩, hget ⟨b, hb⟩] using this

theorem lt1_standardizeP7_nat (p : P7) (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val)
    (a b : Nat) (ha : a < 7) (hb : b < 7) :
    lt1 ((standardizeP7 p).get a) ((standardizeP7 p).get b) = lt1 (p.get a) (p.get b) :=
  lt1_standardizeP7 p hdist ⟨a, ha⟩ ⟨b, hb⟩

theorem subRawP7_distinct {n : Nat} (σ : Perm n) (i0 i1 i2 i3 i4 i5 i6 : Fin n)
    (hd : allDistinct7 i0 i1 i2 i3 i4 i5 i6) :
    ∀ a b : Fin 7, a ≠ b →
      (subRawP7 σ i0 i1 i2 i3 i4 i5 i6).get a.val ≠ (subRawP7 σ i0 i1 i2 i3 i4 i5 i6).get b.val := by
  intro a b hab heq
  let H := subPerm7 σ i0 i1 i2 i3 i4 i5 i6 hd
  have hval : (H.val a).val = (H.val b).val := by
    dsimp [H, subPerm7]; rw [heq]
  exact hab (H.inj a b (Fin.ext hval))

theorem count2413P7_standardize (p : P7)
    (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val) :
    count2413P7 (standardizeP7 p) = count2413P7 p := by
  have hlt := p7_lt_iff_of_standardize p hdist
  have his : ∀ (a b c d : Fin 7),
      is2413 ((standardizeP7 p).get a.val) ((standardizeP7 p).get b.val)
             ((standardizeP7 p).get c.val) ((standardizeP7 p).get d.val) =
      is2413 (p.get a.val) (p.get b.val) (p.get c.val) (p.get d.val) := fun a b c d =>
    is2413_of_lt_iff (hlt c.val a.val c.isLt a.isLt) (hlt a.val d.val a.isLt d.isLt) (hlt d.val b.val d.isLt b.isLt)
  unfold count2413P7
  have hg0 : ∀ q : P7, q.v0 = q.get (0 : Fin 7).val := fun _ => rfl
  have hg1 : ∀ q : P7, q.v1 = q.get (1 : Fin 7).val := fun _ => rfl
  have hg2 : ∀ q : P7, q.v2 = q.get (2 : Fin 7).val := fun _ => rfl
  have hg3 : ∀ q : P7, q.v3 = q.get (3 : Fin 7).val := fun _ => rfl
  have hg4 : ∀ q : P7, q.v4 = q.get (4 : Fin 7).val := fun _ => rfl
  have hg5 : ∀ q : P7, q.v5 = q.get (5 : Fin 7).val := fun _ => rfl
  have hg6 : ∀ q : P7, q.v6 = q.get (6 : Fin 7).val := fun _ => rfl
  simp only [hg0, hg1, hg2, hg3, hg4, hg5, hg6, his]

theorem splits14_lt7 : splits14.all (fun sp =>
    decide (sp.ra0 < 7 ∧ sp.ra1 < 7 ∧ sp.ra2 < 7 ∧ sp.ra3 < 7 ∧
            sp.rb0 < 7 ∧ sp.rb1 < 7 ∧ sp.rb2 < 7 ∧ sp.rb3 < 7)) = true := by decide +kernel

theorem splits35_lt7 : splits35.all (fun sp =>
    decide (sp.r0 < 7 ∧ sp.r1 < 7 ∧ sp.r2 < 7 ∧
            sp.ra0 < 7 ∧ sp.ra1 < 7 ∧ sp.ra2 < 7 ∧ sp.ra3 < 7 ∧ sp.ra4 < 7 ∧
            sp.rb0 < 7 ∧ sp.rb1 < 7 ∧ sp.rb2 < 7 ∧ sp.rb3 < 7 ∧ sp.rb4 < 7)) = true := by decide +kernel

theorem splits56_lt7 : splits56.all (fun sp =>
    decide (sp.r0 < 7 ∧ sp.r1 < 7 ∧ sp.r2 < 7 ∧ sp.r3 < 7 ∧ sp.r4 < 7 ∧ sp.u < 7 ∧ sp.v < 7)) = true := by
  decide +kernel

theorem statSplits_lt7 : statSplits.all (fun sp =>
    decide (sp.va0 < 7 ∧ sp.va1 < 7 ∧ sp.va2 < 7 ∧ sp.va3 < 7 ∧
            sp.vb0 < 7 ∧ sp.vb1 < 7 ∧ sp.vb2 < 7 ∧ sp.vb3 < 7)) = true := by decide +kernel

private theorem foldl_congr {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.Mem.head _)]
    exact ih (g init a) (fun acc x hx => h acc x (List.Mem.tail _ hx))

theorem foldl_eq_sumListInt {α : Type} (l : List α) (f : α → Int) (g : Int → α → Int)
    (hstep : ∀ acc x, g acc x = acc + f x) :
    l.foldl g 0 = sumListInt l f := by
  unfold sumListInt
  exact foldl_congr l g (fun acc x => acc + f x) 0 (fun acc x _ => hstep acc x)

theorem sos14Single_standardize (p : P7)
    (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val) :
    sos14Single (standardizeP7 p) = sos14Single p := by
  have hlt := lt1_standardizeP7_nat p hdist
  unfold sos14Single
  apply foldl_congr splits14; intro acc sp hmem
  have hsp := of_decide_eq_true ((List.all_eq_true.mp splits14_lt7) sp hmem)
  simp only [lehmer4, hlt _ _ hsp.1 hsp.2.1, hlt _ _ hsp.1 hsp.2.2.1, hlt _ _ hsp.1 hsp.2.2.2.1,
             hlt _ _ hsp.2.1 hsp.2.2.1, hlt _ _ hsp.2.1 hsp.2.2.2.1, hlt _ _ hsp.2.2.1 hsp.2.2.2.1,
             hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.1, hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1,
             hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2, hlt _ _ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1,
             hlt _ _ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2, hlt _ _ hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2]

theorem sos35Single_standardize (p : P7)
    (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val) :
    sos35Single (standardizeP7 p) = sos35Single p := by
  have hlt := lt1_standardizeP7_nat p hdist
  unfold sos35Single
  apply foldl_congr splits35; intro acc sp hmem
  have hsp := of_decide_eq_true ((List.all_eq_true.mp splits35_lt7) sp hmem)
  have h3 : lehmer3 ((standardizeP7 p).get sp.r0) ((standardizeP7 p).get sp.r1) ((standardizeP7 p).get sp.r2) =
            lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) := by
    unfold lehmer3
    rw [hlt _ _ hsp.1 hsp.2.1, hlt _ _ hsp.1 hsp.2.2.1, hlt _ _ hsp.2.1 hsp.2.2.1]
  have h5a : lehmer5 ((standardizeP7 p).get sp.ra0) ((standardizeP7 p).get sp.ra1)
                     ((standardizeP7 p).get sp.ra2) ((standardizeP7 p).get sp.ra3)
                     ((standardizeP7 p).get sp.ra4) =
             lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) := by
    unfold lehmer5
    have h0 := hsp.2.2.2.1; have h1 := hsp.2.2.2.2.1; have h2 := hsp.2.2.2.2.2.1
    have h3' := hsp.2.2.2.2.2.2.1; have h4 := hsp.2.2.2.2.2.2.2.1
    rw [hlt _ _ h0 h1, hlt _ _ h0 h2, hlt _ _ h0 h3', hlt _ _ h0 h4,
        hlt _ _ h1 h2, hlt _ _ h1 h3', hlt _ _ h1 h4,
        hlt _ _ h2 h3', hlt _ _ h2 h4, hlt _ _ h3' h4]
  have h5b : lehmer5 ((standardizeP7 p).get sp.rb0) ((standardizeP7 p).get sp.rb1)
                     ((standardizeP7 p).get sp.rb2) ((standardizeP7 p).get sp.rb3)
                     ((standardizeP7 p).get sp.rb4) =
             lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) := by
    unfold lehmer5
    have h0 := hsp.2.2.2.2.2.2.2.2.1; have h1 := hsp.2.2.2.2.2.2.2.2.2.1
    have h2 := hsp.2.2.2.2.2.2.2.2.2.2.1; have h3' := hsp.2.2.2.2.2.2.2.2.2.2.2.1
    have h4 := hsp.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hlt _ _ h0 h1, hlt _ _ h0 h2, hlt _ _ h0 h3', hlt _ _ h0 h4,
        hlt _ _ h1 h2, hlt _ _ h1 h3', hlt _ _ h1 h4,
        hlt _ _ h2 h3', hlt _ _ h2 h4, hlt _ _ h3' h4]
  dsimp only
  rw [h3, h5a, h5b]

theorem sos56Single_standardize (p : P7)
    (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val) :
    sos56Single (standardizeP7 p) = sos56Single p := by
  have hlt := lt1_standardizeP7_nat p hdist
  unfold sos56Single
  apply foldl_congr splits56; intro acc sp hmem
  have hsp := of_decide_eq_true ((List.all_eq_true.mp splits56_lt7) sp hmem)
  have h0 := hsp.1; have h1 := hsp.2.1; have h2 := hsp.2.2.1
  have h3 := hsp.2.2.2.1; have h4 := hsp.2.2.2.2.1
  have hu := hsp.2.2.2.2.2.1; have hv := hsp.2.2.2.2.2.2
  have h5 : lehmer5 ((standardizeP7 p).get sp.r0) ((standardizeP7 p).get sp.r1)
                    ((standardizeP7 p).get sp.r2) ((standardizeP7 p).get sp.r3)
                    ((standardizeP7 p).get sp.r4) =
            lehmer5 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) (p.get sp.r3) (p.get sp.r4) := by
    unfold lehmer5
    rw [hlt _ _ h0 h1, hlt _ _ h0 h2, hlt _ _ h0 h3, hlt _ _ h0 h4,
        hlt _ _ h1 h2, hlt _ _ h1 h3, hlt _ _ h1 h4,
        hlt _ _ h2 h3, hlt _ _ h2 h4, hlt _ _ h3 h4]
  dsimp only
  rw [h5, hlt _ _ hu h0, hlt _ _ hu h1, hlt _ _ hu h2, hlt _ _ hu h3, hlt _ _ hu h4,
      hlt _ _ hv h0, hlt _ _ hv h1, hlt _ _ hv h2, hlt _ _ hv h3, hlt _ _ hv h4]

theorem statSingle_standardize (p : P7)
    (hdist : ∀ i j : Fin 7, i ≠ j → p.get i.val ≠ p.get j.val) :
    statSingle (standardizeP7 p) = statSingle p := by
  have hlt := lt1_standardizeP7_nat p hdist
  have hltp := p7_lt_iff_of_standardize p hdist
  unfold statSingle
  apply foldl_congr statSplits; intro acc sp hmem
  have hsp := of_decide_eq_true ((List.all_eq_true.mp statSplits_lt7) sp hmem)
  have ha0 := hsp.1; have ha1 := hsp.2.1; have ha2 := hsp.2.2.1; have ha3 := hsp.2.2.2.1
  have hb0 := hsp.2.2.2.2.1; have hb1 := hsp.2.2.2.2.2.1
  have hb2 := hsp.2.2.2.2.2.2.1; have hb3 := hsp.2.2.2.2.2.2.2
  have his := is2413_of_lt_iff (hltp sp.va2 sp.va0 ha2 ha0) (hltp sp.va0 sp.va3 ha0 ha3) (hltp sp.va3 sp.va1 ha3 ha1)
  have h4 : lehmer4 ((standardizeP7 p).get sp.vb0) ((standardizeP7 p).get sp.vb1)
                    ((standardizeP7 p).get sp.vb2) ((standardizeP7 p).get sp.vb3) =
            lehmer4 (p.get sp.vb0) (p.get sp.vb1) (p.get sp.vb2) (p.get sp.vb3) := by
    unfold lehmer4
    rw [hlt _ _ hb0 hb1, hlt _ _ hb0 hb2, hlt _ _ hb0 hb3,
        hlt _ _ hb1 hb2, hlt _ _ hb1 hb3, hlt _ _ hb2 hb3]
  dsimp only
  rw [his, h4]

-- ============================================================================
-- 2. Exact `C_4` Rotation Invariance (`count2413_rot90` and `sumInc7_rot90`)
-- ============================================================================

/-- `count2413 (rot90 σ) = count2413 σ` for EVERY `n : Nat` and EVERY `σ : Perm n`. -/
theorem count2413_rot90 {n : Nat} (σ : Perm n) : count2413 (rot90 σ) = count2413 σ := by
  unfold count2413
  let e : Fin n → Fin n := fun x => finRev (σ.val x)
  let eInv : Fin n → Fin n := (rot90 σ).val
  have he1 : ∀ x, eInv (e x) = x := fun x => rot90_spec σ x
  have he2 : ∀ y, e (eInv y) = y := by
    intro y; dsimp [e, eInv, rot90]; rw [σ.val_invPerm, finRev_invol]
  -- Apply bijection `e` to all 4 variables and permute `(i0, i1, i2, i3) ↦ (i1, i3, i0, i2)`!
  rw [← sumNat_bij e eInv he1 he2]
  have s1 : ∀ i1 : Fin n,
      (sumNat n fun j1 => sumNat n fun j2 => sumNat n fun j3 =>
        if (e i1).val < j1.val ∧ j1.val < j2.val ∧ j2.val < j3.val ∧
           is2413 ((rot90 σ).val (e i1)).val ((rot90 σ).val j1).val
                  ((rot90 σ).val j2).val ((rot90 σ).val j3).val = true
        then 1 else 0) =
      (sumNat n fun i3 => sumNat n fun i0 => sumNat n fun i2 =>
        if (e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
           is2413 i1.val i3.val i0.val i2.val = true
        then 1 else 0) := by
    intro i1
    rw [← sumNat_bij e eInv he1 he2]; apply sumNat_congr; intro i3
    rw [← sumNat_bij e eInv he1 he2]; apply sumNat_congr; intro i0
    rw [← sumNat_bij e eInv he1 he2]; apply sumNat_congr; intro i2
    dsimp only [e]; simp only [rot90_spec]
  rw [sumNat_congr s1]
  -- Reorder nested sums `(i1, i3, i0, i2) -> (i0, i1, i2, i3)`!
  -- Swap i1 with i3, i0, i2 via `sumNat_swap`:
  have sw : (sumNat n fun i1 => sumNat n fun i3 => sumNat n fun i0 => sumNat n fun i2 =>
        if (e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
           is2413 i1.val i3.val i0.val i2.val = true then 1 else 0) =
      (sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if (e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
           is2413 i1.val i3.val i0.val i2.val = true then 1 else 0) := by
    have stepA : ∀ i1 : Fin n,
        (sumNat n fun i3 => sumNat n fun i0 => sumNat n fun i2 =>
          if (e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
             is2413 i1.val i3.val i0.val i2.val = true then 1 else 0) =
        (sumNat n fun i0 => sumNat n fun i2 => sumNat n fun i3 =>
          if (e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
             is2413 i1.val i3.val i0.val i2.val = true then 1 else 0) := by
      intro i1
      rw [sumNat_swap]; apply sumNat_congr; intro i0; rw [sumNat_swap]
    rw [sumNat_congr stepA, sumNat_swap]
  rw [sw]
  apply sumNat_congr; intro i0; apply sumNat_congr; intro i1
  apply sumNat_congr; intro i2; apply sumNat_congr; intro i3
  -- Notice `(e i1 < e i3 < e i0 < e i2) ↔ (σ i2 < σ i0 < σ i3 < σ i1) ↔ is2413 (σ i0..i3)`
  -- AND `is2413 i1 i3 i0 i2 ↔ i0 < i1 < i2 < i3`!
  have hiff : ((e i1).val < (e i3).val ∧ (e i3).val < (e i0).val ∧ (e i0).val < (e i2).val ∧
               is2413 i1.val i3.val i0.val i2.val = true) ↔
              (i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
               is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true) := by
    simp only [e, finRev, is2413, Bool.and_eq_true, decide_eq_true_eq]
    have h0 := (σ.val i0).isLt; have h1 := (σ.val i1).isLt
    have h2 := (σ.val i2).isLt; have h3 := (σ.val i3).isLt
    omega
  by_cases hc : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

theorem count2413_rotC4 {n : Nat} (k : Nat) (σ : Perm n) :
    count2413 (rotC4 k σ) = count2413 σ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rotC4, count2413_rot90, ih]

/-- Given ANY 7 pairwise distinct indices `(x0..x6)`, compute the standardized `P7` of `σ`
    restricted to `{x0..x6}` sorted in ascending `x`-order. -/
private def sortedSubP7 {n : Nat} (σ : Perm n) (x0 x1 x2 x3 x4 x5 x6 : Fin n)
    (hd : allDistinct7 x0 x1 x2 x3 x4 x5 x6) : P7 :=
  let rPerm := subPerm7 (idPerm n) x0 x1 x2 x3 x4 x5 x6 hd
  let sPerm := invPerm rPerm
  let xs := pick7 x0 x1 x2 x3 x4 x5 x6
  standardizeP7 (subRawP7 σ
    (xs (sPerm.val 0).val) (xs (sPerm.val 1).val) (xs (sPerm.val 2).val) (xs (sPerm.val 3).val)
    (xs (sPerm.val 4).val) (xs (sPerm.val 5).val) (xs (sPerm.val 6).val))

private theorem sortedSubP7_of_pick {n : Nat} (σ : Perm n) (w0 w1 w2 w3 w4 w5 w6 : Fin n)
    (h01 : w0.val < w1.val) (h12 : w1.val < w2.val) (h23 : w2.val < w3.val)
    (h34 : w3.val < w4.val) (h45 : w4.val < w5.val) (h56 : w5.val < w6.val)
    (π : P7) (hπ : π ∈ allPerms7P7)
    (hd : allDistinct7 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
                       (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
                       (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
                       (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6)) :
    sortedSubP7 σ (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) hd =
    standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6) := by
  -- Show that `sPerm` recovers `(w0, w1, w2, w3, w4, w5, w6)` exactly!
  unfold sortedSubP7
  let x0 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v0
  let x1 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v1
  let x2 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v2
  let x3 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v3
  let x4 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v4
  let x5 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v5
  let x6 := pick7 w0 w1 w2 w3 w4 w5 w6 π.v6
  let rPerm := subPerm7 (idPerm n) x0 x1 x2 x3 x4 x5 x6 hd
  let sPerm := invPerm rPerm
  let xs := pick7 x0 x1 x2 x3 x4 x5 x6
  have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
  have hπ_lt : ∀ k : Fin 7, π.get k.val < 7 := by
    intro k; match k with
    | ⟨0, _⟩ => exact hval.1 | ⟨1, _⟩ => exact hval.2.1 | ⟨2, _⟩ => exact hval.2.2.1
    | ⟨3, _⟩ => exact hval.2.2.2.1 | ⟨4, _⟩ => exact hval.2.2.2.2.1
    | ⟨5, _⟩ => exact hval.2.2.2.2.2.1 | ⟨6, _⟩ => exact hval.2.2.2.2.2.2.1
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
  have hstd : standardizeP7 π = π := eq_of_beq ((List.all_eq_true.mp allPerms7P7_std) π hπ)
  have hr_eq : ∀ k : Fin 7, (rPerm.val k).val = π.get k.val := by
    intro k
    have hlt_eq : ∀ a b : Fin 7, lt1 (xs a.val).val (xs b.val).val = lt1 (π.get a.val) (π.get b.val) := by
      intro a b
      have ea : xs a.val = pick7 w0 w1 w2 w3 w4 w5 w6 (π.get a.val) := by
        match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
      have eb : xs b.val = pick7 w0 w1 w2 w3 w4 w5 w6 (π.get b.val) := by
        match b with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
      rw [ea, eb]; unfold lt1
      have hiff := hpw_lt (π.get b.val) (π.get a.val) (hπ_lt b) (hπ_lt a)
      by_cases h : π.get b.val < π.get a.val
      · have h' := hiff.mpr h; simp [h, h']
      · have h' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 (π.get b.val)).val <
                    (pick7 w0 w1 w2 w3 w4 w5 w6 (π.get a.val)).val) := fun hc => h (hiff.mp hc)
        simp [h, h']
    have hrank_π : rankInP7 π (π.get k.val) = π.get k.val := by
      match k with
      | ⟨0, _⟩ => exact congrArg P7.v0 hstd
      | ⟨1, _⟩ => exact congrArg P7.v1 hstd
      | ⟨2, _⟩ => exact congrArg P7.v2 hstd
      | ⟨3, _⟩ => exact congrArg P7.v3 hstd
      | ⟨4, _⟩ => exact congrArg P7.v4 hstd
      | ⟨5, _⟩ => exact congrArg P7.v5 hstd
      | ⟨6, _⟩ => exact congrArg P7.v6 hstd
    rw [← hrank_π]
    have hpx : (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val = (xs k.val).val := by
      match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
    have h0 : lt1 (xs k.val).val (xs 0).val = lt1 (π.get k.val) (π.get 0) := hlt_eq k 0
    have h1 : lt1 (xs k.val).val (xs 1).val = lt1 (π.get k.val) (π.get 1) := hlt_eq k 1
    have h2 : lt1 (xs k.val).val (xs 2).val = lt1 (π.get k.val) (π.get 2) := hlt_eq k 2
    have h3 : lt1 (xs k.val).val (xs 3).val = lt1 (π.get k.val) (π.get 3) := hlt_eq k 3
    have h4 : lt1 (xs k.val).val (xs 4).val = lt1 (π.get k.val) (π.get 4) := hlt_eq k 4
    have h5 : lt1 (xs k.val).val (xs 5).val = lt1 (π.get k.val) (π.get 5) := hlt_eq k 5
    have h6 : lt1 (xs k.val).val (xs 6).val = lt1 (π.get k.val) (π.get 6) := hlt_eq k 6
    change lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 0).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 1).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 2).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 3).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 4).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 5).val +
           lt1 ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val) (xs 6).val =
           lt1 (π.get k.val) (π.get 0) + lt1 (π.get k.val) (π.get 1) +
           lt1 (π.get k.val) (π.get 2) + lt1 (π.get k.val) (π.get 3) +
           lt1 (π.get k.val) (π.get 4) + lt1 (π.get k.val) (π.get 5) +
           lt1 (π.get k.val) (π.get 6)
    rw [hpx, h0, h1, h2, h3, h4, h5, h6]
  have hxs_k : ∀ k : Fin 7, xs k.val = pick7 w0 w1 w2 w3 w4 w5 w6 (π.get k.val) := by
    intro k; match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
  have hxs_s : ∀ j : Fin 7, xs (sPerm.val j).val = pick7 w0 w1 w2 w3 w4 w5 w6 j.val := by
    intro j
    rw [hxs_k (sPerm.val j), ← hr_eq (sPerm.val j), congrArg Fin.val (rPerm.val_invPerm j)]
  change standardizeP7 (subRawP7 σ (xs (sPerm.val 0).val) (xs (sPerm.val 1).val) (xs (sPerm.val 2).val)
                                   (xs (sPerm.val 3).val) (xs (sPerm.val 4).val) (xs (sPerm.val 5).val)
                                   (xs (sPerm.val 6).val)) = _
  rw [hxs_s 0, hxs_s 1, hxs_s 2, hxs_s 3, hxs_s 4, hxs_s 5, hxs_s 6]
  rfl

private theorem standardizeP7_eq_of_lt1 (p q : P7)
    (h : ∀ a b : Fin 7, lt1 (p.get a.val) (p.get b.val) = lt1 (q.get a.val) (q.get b.val)) :
    standardizeP7 p = standardizeP7 q := by
  have hr : ∀ k : Fin 7, rankInP7 p (p.get k.val) = rankInP7 q (q.get k.val) := by
    intro k
    have h0 := h k 0; have h1 := h k 1; have h2 := h k 2; have h3 := h k 3
    have h4 := h k 4; have h5 := h k 5; have h6 := h k 6
    change lt1 (p.get k.val) (p.get (0 : Fin 7).val) + lt1 (p.get k.val) (p.get (1 : Fin 7).val) +
           lt1 (p.get k.val) (p.get (2 : Fin 7).val) + lt1 (p.get k.val) (p.get (3 : Fin 7).val) +
           lt1 (p.get k.val) (p.get (4 : Fin 7).val) + lt1 (p.get k.val) (p.get (5 : Fin 7).val) +
           lt1 (p.get k.val) (p.get (6 : Fin 7).val) =
           lt1 (q.get k.val) (q.get (0 : Fin 7).val) + lt1 (q.get k.val) (q.get (1 : Fin 7).val) +
           lt1 (q.get k.val) (q.get (2 : Fin 7).val) + lt1 (q.get k.val) (q.get (3 : Fin 7).val) +
           lt1 (q.get k.val) (q.get (4 : Fin 7).val) + lt1 (q.get k.val) (q.get (5 : Fin 7).val) +
           lt1 (q.get k.val) (q.get (6 : Fin 7).val)
    rw [h0, h1, h2, h3, h4, h5, h6]
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3
  have r4 := hr 4; have r5 := hr 5; have r6 := hr 6
  change P7.mk (rankInP7 p (p.get (0 : Fin 7).val)) (rankInP7 p (p.get (1 : Fin 7).val))
               (rankInP7 p (p.get (2 : Fin 7).val)) (rankInP7 p (p.get (3 : Fin 7).val))
               (rankInP7 p (p.get (4 : Fin 7).val)) (rankInP7 p (p.get (5 : Fin 7).val))
               (rankInP7 p (p.get (6 : Fin 7).val)) =
         P7.mk (rankInP7 q (q.get (0 : Fin 7).val)) (rankInP7 q (q.get (1 : Fin 7).val))
               (rankInP7 q (q.get (2 : Fin 7).val)) (rankInP7 q (q.get (3 : Fin 7).val))
               (rankInP7 q (q.get (4 : Fin 7).val)) (rankInP7 q (q.get (5 : Fin 7).val))
               (rankInP7 q (q.get (6 : Fin 7).val))
  rw [r0, r1, r2, r3, r4, r5, r6]

/-- Key `rot90` action on a sorted 7-tuple: rotating `σ` by 90° rotates the induced `P7` by `rot90P7`! -/
theorem sumInc7_rot90 {n : Nat} (σ : Perm n) (F : P7 → Int) :
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (standardizeP7 (subRawP7 (rot90 σ) w0 w1 w2 w3 w4 w5 w6))) =
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (rot90P7 (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)))) := by
  let e : Fin n → Fin n := fun x => finRev (σ.val x)
  let eInv : Fin n → Fin n := (rot90 σ).val
  have he1 : ∀ x, eInv (e x) = x := fun x => rot90_spec σ x
  have he2 : ∀ y, e (eInv y) = y := by
    intro y; dsimp [e, eInv, rot90]; rw [σ.val_invPerm, finRev_invol]
  have he_inj : ∀ a b, e a = e b → a = b := fun a b h => by
    have := congrArg eInv h; rw [he1, he1] at this; exact this
  -- Compare `5040 * LHS` and `5040 * RHS` via `sumDistinct7_eq_sumInc7`!
  let G1 : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int := fun x0 x1 x2 x3 x4 x5 x6 =>
    if hd : allDistinct7 x0 x1 x2 x3 x4 x5 x6 then F (sortedSubP7 (rot90 σ) x0 x1 x2 x3 x4 x5 x6 hd) else 0
  let G2 : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int := fun x0 x1 x2 x3 x4 x5 x6 =>
    if hd : allDistinct7 x0 x1 x2 x3 x4 x5 x6 then F (rot90P7 (sortedSubP7 σ x0 x1 x2 x3 x4 x5 x6 hd)) else 0
  have h1 : sumDistinct7 n G1 =
      5040 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (standardizeP7 (subRawP7 (rot90 σ) w0 w1 w2 w3 w4 w5 w6))) := by
    rw [sumDistinct7_eq_sumInc7, ← sumInc7_mul_left]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    have hcon : ∀ π ∈ allPerms7P7,
        G1 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        F (standardizeP7 (subRawP7 (rot90 σ) w0 w1 w2 w3 w4 w5 w6)) := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have hpinj : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b →
          pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab heq; have hv := congrArg Fin.val heq
        match a, ha, b, hb with
        | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
        | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
        | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
        | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
        | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
        | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
          simp only [pick7] at hv; omega
      have hd : allDistinct7 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) :=
        ⟨hpinj _ _ hval.1 hval.2.1 hval.2.2.2.2.2.2.2.1,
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
      dsimp only [G1]
      rw [dif_pos hd, sortedSubP7_of_pick (rot90 σ) w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56 π hπ hd]
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_const, allPerms7P7_len]; rfl
  have h2 : sumDistinct7 n G2 =
      5040 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (rot90P7 (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)))) := by
    rw [sumDistinct7_eq_sumInc7, ← sumInc7_mul_left]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    have hcon : ∀ π ∈ allPerms7P7,
        G2 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
           (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        F (rot90P7 (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have hpinj : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b →
          pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab heq; have hv := congrArg Fin.val heq
        match a, ha, b, hb with
        | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
        | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
        | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
        | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
        | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
        | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ =>
          simp only [pick7] at hv; omega
      have hd : allDistinct7 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
                             (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) :=
        ⟨hpinj _ _ hval.1 hval.2.1 hval.2.2.2.2.2.2.2.1,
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
      dsimp only [G2]
      rw [dif_pos hd, sortedSubP7_of_pick σ w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56 π hπ hd]
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_const, allPerms7P7_len]; rfl
  -- Prove `sumDistinct7 n G1 = sumDistinct7 n G2` by applying `sumInt_bij e eInv` 7 times!
  have h12 : sumDistinct7 n G1 = sumDistinct7 n G2 := by
    unfold sumDistinct7
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x0
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x1
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x2
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x3
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x4
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x5
    rw [← sumInt_bij e eInv he1 he2]; apply sumInt_congr; intro x6
    have hd_iff : allDistinct7 (e x0) (e x1) (e x2) (e x3) (e x4) (e x5) (e x6) ↔
                  allDistinct7 x0 x1 x2 x3 x4 x5 x6 := by
      unfold allDistinct7
      have hne : ∀ a b, e a ≠ e b ↔ a ≠ b := fun a b =>
        ⟨fun h heq => h (congrArg e heq), fun h heq => h (he_inj a b heq)⟩
      simp only [hne]
    by_cases hd : allDistinct7 x0 x1 x2 x3 x4 x5 x6
    · have hde : allDistinct7 (e x0) (e x1) (e x2) (e x3) (e x4) (e x5) (e x6) := hd_iff.mpr hd
      rw [if_pos hde, if_pos hd]
      dsimp only [G1, G2]
      rw [dif_pos hde, dif_pos hd]
      congr 1
      -- Show `sortedSubP7 (rot90 σ) (e x0..e x6) hde = rot90P7 (sortedSubP7 σ x0..x6 hd)`!
      -- Sort `x0..x6` into `w0 < ... < w6` first; then `e w_k` sorted in ascending order is `e w_{findIdxP7 H (6-j)}`!
      let rX := subPerm7 (idPerm n) x0 x1 x2 x3 x4 x5 x6 hd
      let sX := invPerm rX
      let xs := pick7 x0 x1 x2 x3 x4 x5 x6
      let w0 := xs (sX.val 0).val; let w1 := xs (sX.val 1).val; let w2 := xs (sX.val 2).val
      let w3 := xs (sX.val 3).val; let w4 := xs (sX.val 4).val; let w5 := xs (sX.val 5).val
      let w6 := xs (sX.val 6).val
      have hpx_get : ∀ k : Fin 7, (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get k.val = (xs k.val).val := by
        intro k; match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
      have hdist_x : ∀ i j : Fin 7, i ≠ j →
          (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get i.val ≠
          (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get j.val :=
        subRawP7_distinct (idPerm n) x0 x1 x2 x3 x4 x5 x6 hd
      have hwlt : ∀ a b : Fin 7, a.val < b.val → (xs (sX.val a).val).val < (xs (sX.val b).val).val := by
        intro a b hab
        rw [← hpx_get (sX.val a), ← hpx_get (sX.val b), ← rankInP7_lt_iff _ hdist_x (sX.val a) (sX.val b)]
        have ha : rankInP7 (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6)
                    ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get (sX.val a).val) = a.val :=
          congrArg Fin.val (rX.val_invPerm a)
        have hb : rankInP7 (subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6)
                    ((subRawP7 (idPerm n) x0 x1 x2 x3 x4 x5 x6).get (sX.val b).val) = b.val :=
          congrArg Fin.val (rX.val_invPerm b)
        rw [ha, hb]; exact hab
      have hdw : allDistinct7 w0 w1 w2 w3 w4 w5 w6 :=
        allDistinct7_of_inc (hwlt 0 1 (by decide)) (hwlt 1 2 (by decide)) (hwlt 2 3 (by decide))
                            (hwlt 3 4 (by decide)) (hwlt 4 5 (by decide)) (hwlt 5 6 (by decide))
      let HPerm : Perm 7 := subPerm7 σ w0 w1 w2 w3 w4 w5 w6 hdw
      let H := permToP7 HPerm
      have hH_eq : sortedSubP7 σ x0 x1 x2 x3 x4 x5 x6 hd = H := rfl
      rw [hH_eq]
      -- The 7 sorted elements of `{e w0, ..., e w6}` are `z_j := e (pick7 w0..w6 ((rot90 HPerm).val j).val)`!
      let ws := pick7 w0 w1 w2 w3 w4 w5 w6
      let RPerm := rot90 HPerm
      let z0 := e (ws (RPerm.val 0).val); let z1 := e (ws (RPerm.val 1).val); let z2 := e (ws (RPerm.val 2).val)
      let z3 := e (ws (RPerm.val 3).val); let z4 := e (ws (RPerm.val 4).val); let z5 := e (ws (RPerm.val 5).val)
      let z6 := e (ws (RPerm.val 6).val)
      have hzlt : ∀ a b : Fin 7, a.val < b.val → (e (ws (RPerm.val a).val)).val < (e (ws (RPerm.val b).val)).val := by
        intro a b hab
        have h1 : (σ.val (ws (RPerm.val b).val)).val < (σ.val (ws (RPerm.val a).val)).val := by
          have hdw_s := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
          have hgw : ∀ k : Fin 7, (subRawP7 σ w0 w1 w2 w3 w4 w5 w6).get k.val = (σ.val (ws k.val)).val := by
            intro k; match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
          rw [← hgw (RPerm.val b), ← hgw (RPerm.val a),
              ← rankInP7_lt_iff _ hdw_s (RPerm.val b) (RPerm.val a)]
          have hra : (HPerm.val (RPerm.val a)).val = 6 - a.val := by
            dsimp [RPerm, rot90]; rw [HPerm.val_invPerm]; rfl
          have hrb : (HPerm.val (RPerm.val b)).val = 6 - b.val := by
            dsimp [RPerm, rot90]; rw [HPerm.val_invPerm]; rfl
          dsimp [HPerm, subPerm7] at hra hrb
          omega
        dsimp [e, finRev]
        have hlt1 := (σ.val (ws (RPerm.val a).val)).isLt
        have hlt2 := (σ.val (ws (RPerm.val b).val)).isLt
        omega
      -- And `(e x0..e x6)` is a permutation of `(z0..z6)` via `π_e : Perm 7` = `(invPerm RPerm) ∘ rX`!
      let πePerm : Perm 7 :=
        { val := fun k => (invPerm RPerm).val (rX.val k)
          inj := fun a b h => rX.inj a b ((invPerm RPerm).inj _ _ h) }
      have hπe_mem : permToP7 πePerm ∈ allPerms7P7 := permToP7_mem_allPerms7P7 πePerm
      have hpick_z : ∀ k : Fin 7, pick7 z0 z1 z2 z3 z4 z5 z6 ((invPerm RPerm).val (rX.val k)).val = e (xs k.val) := by
        intro k
        have hzp : ∀ j : Fin 7, pick7 z0 z1 z2 z3 z4 z5 z6 j.val = e (ws (RPerm.val j).val) := by
          intro j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
        rw [hzp, RPerm.val_invPerm]
        have hwp : ∀ j : Fin 7, ws j.val = xs (sX.val j).val := by
          intro j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
        rw [hwp, rX.invPerm_val]
      have he0 : e x0 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v0 := (hpick_z 0).symm
      have he1' : e x1 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v1 := (hpick_z 1).symm
      have he2' : e x2 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v2 := (hpick_z 2).symm
      have he3 : e x3 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v3 := (hpick_z 3).symm
      have he4 : e x4 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v4 := (hpick_z 4).symm
      have he5 : e x5 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v5 := (hpick_z 5).symm
      have he6 : e x6 = pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v6 := (hpick_z 6).symm
      -- Rewrite `sortedSubP7 (rot90 σ) (e x0..e x6)` using `sortedSubP7_of_pick` on `(z0..z6)`!
      have hsp_eq : sortedSubP7 (rot90 σ) (e x0) (e x1) (e x2) (e x3) (e x4) (e x5) (e x6) hde =
                    standardizeP7 (subRawP7 (rot90 σ) z0 z1 z2 z3 z4 z5 z6) := by
        -- Transport `hde` along `he0..he6`
        have hde' : allDistinct7 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v0)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v1)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v2)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v3)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v4)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v5)
                                 (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v6) := by
          rw [← he0, ← he1', ← he2', ← he3, ← he4, ← he5, ← he6]; exact hde
        have hproof := sortedSubP7_of_pick (rot90 σ) z0 z1 z2 z3 z4 z5 z6
          (hzlt 0 1 (by decide)) (hzlt 1 2 (by decide)) (hzlt 2 3 (by decide))
          (hzlt 3 4 (by decide)) (hzlt 4 5 (by decide)) (hzlt 5 6 (by decide))
          (permToP7 πePerm) hπe_mem hde'
        -- Proof irrelevance on `hde` after rewriting `he0..he6`
        have hrew : sortedSubP7 (rot90 σ) (e x0) (e x1) (e x2) (e x3) (e x4) (e x5) (e x6) hde =
                    sortedSubP7 (rot90 σ)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v0)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v1)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v2)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v3)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v4)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v5)
                      (pick7 z0 z1 z2 z3 z4 z5 z6 (permToP7 πePerm).v6) hde' := by
          simp only [← he0, ← he1', ← he2', ← he3, ← he4, ← he5, ← he6]
        rw [hrew, hproof]
      rw [hsp_eq]
      -- Finally, `subRawP7 (rot90 σ) z0..z6 = ⟨ws (RPerm 0), ..., ws (RPerm 6)⟩` has the EXACT SAME
      -- pairwise `<` order as `permToP7 RPerm = rot90P7 H`!
      have hrot_eq : permToP7 RPerm = rot90P7 H := by
        have hfind_aux : ∀ (t k : Fin 7), (HPerm.val k).val = t.val → findIdxP7 H t.val = k.val := by
          intro t k hk
          have hne : ∀ j : Fin 7, j.val ≠ k.val → (HPerm.val j).val ≠ t.val := fun j hjk h =>
            hjk (congrArg Fin.val (HPerm.inj j k (Fin.ext (by omega))))
          dsimp [findIdxP7, H, permToP7]
          match k, hk, hne with
          | ⟨0, _⟩, hk, _ =>
            have h0 : (HPerm.val 0).val = t.val := hk; simp [h0]
          | ⟨1, _⟩, hk, hne =>
            have h1 : (HPerm.val 1).val = t.val := hk
            have n0 := hne 0 (show 0 ≠ 1 from by decide); simp [h1, n0]
          | ⟨2, _⟩, hk, hne =>
            have h2 : (HPerm.val 2).val = t.val := hk
            have n0 := hne 0 (show 0 ≠ 2 from by decide); have n1 := hne 1 (show 1 ≠ 2 from by decide)
            simp [h2, n0, n1]
          | ⟨3, _⟩, hk, hne =>
            have h3 : (HPerm.val 3).val = t.val := hk
            have n0 := hne 0 (show 0 ≠ 3 from by decide); have n1 := hne 1 (show 1 ≠ 3 from by decide)
            have n2 := hne 2 (show 2 ≠ 3 from by decide)
            simp [h3, n0, n1, n2]
          | ⟨4, _⟩, hk, hne =>
            have h4 : (HPerm.val 4).val = t.val := hk
            have n0 := hne 0 (show 0 ≠ 4 from by decide); have n1 := hne 1 (show 1 ≠ 4 from by decide)
            have n2 := hne 2 (show 2 ≠ 4 from by decide); have n3 := hne 3 (show 3 ≠ 4 from by decide)
            simp [h4, n0, n1, n2, n3]
          | ⟨5, _⟩, hk, hne =>
            have h5 : (HPerm.val 5).val = t.val := hk
            have n0 := hne 0 (show 0 ≠ 5 from by decide); have n1 := hne 1 (show 1 ≠ 5 from by decide)
            have n2 := hne 2 (show 2 ≠ 5 from by decide); have n3 := hne 3 (show 3 ≠ 5 from by decide)
            have n4 := hne 4 (show 4 ≠ 5 from by decide)
            simp [h5, n0, n1, n2, n3, n4]
          | ⟨6, _⟩, _, hne =>
            have n0 := hne 0 (show 0 ≠ 6 from by decide); have n1 := hne 1 (show 1 ≠ 6 from by decide)
            have n2 := hne 2 (show 2 ≠ 6 from by decide); have n3 := hne 3 (show 3 ≠ 6 from by decide)
            have n4 := hne 4 (show 4 ≠ 6 from by decide); have n5 := hne 5 (show 5 ≠ 6 from by decide)
            simp [n0, n1, n2, n3, n4, n5]
        have hfind : ∀ t : Fin 7, findIdxP7 H t.val = ((invPerm HPerm).val t).val := fun t =>
          hfind_aux t ((invPerm HPerm).val t) (congrArg Fin.val (HPerm.val_invPerm t))
        have f0 : ((invPerm HPerm).val (finRev (0 : Fin 7))).val = findIdxP7 H 6 := (hfind 6).symm
        have f1 : ((invPerm HPerm).val (finRev (1 : Fin 7))).val = findIdxP7 H 5 := (hfind 5).symm
        have f2 : ((invPerm HPerm).val (finRev (2 : Fin 7))).val = findIdxP7 H 4 := (hfind 4).symm
        have f3 : ((invPerm HPerm).val (finRev (3 : Fin 7))).val = findIdxP7 H 3 := (hfind 3).symm
        have f4 : ((invPerm HPerm).val (finRev (4 : Fin 7))).val = findIdxP7 H 2 := (hfind 2).symm
        have f5 : ((invPerm HPerm).val (finRev (5 : Fin 7))).val = findIdxP7 H 1 := (hfind 1).symm
        have f6 : ((invPerm HPerm).val (finRev (6 : Fin 7))).val = findIdxP7 H 0 := (hfind 0).symm
        dsimp [rot90P7, permToP7, RPerm, rot90]
        rw [f0, f1, f2, f3, f4, f5, f6]
      rw [← hrot_eq]
      -- And `standardizeP7 (permToP7 RPerm) = permToP7 RPerm` (since `permToP7 RPerm ∈ allPerms7P7`)!
      have hstd_R : standardizeP7 (permToP7 RPerm) = permToP7 RPerm :=
        eq_of_beq ((List.all_eq_true.mp allPerms7P7_std) (permToP7 RPerm) (permToP7_mem_allPerms7P7 RPerm))
      rw [← hstd_R]
      -- Compare `lt1` on `subRawP7 (rot90 σ) z0..z6` vs `permToP7 RPerm`!
      have hwp_all : ∀ k : Fin 7, ws k.val = xs (sX.val k).val := by
        intro k; match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
      have hlt_rz : ∀ a b : Fin 7,
          lt1 ((subRawP7 (rot90 σ) z0 z1 z2 z3 z4 z5 z6).get a.val)
              ((subRawP7 (rot90 σ) z0 z1 z2 z3 z4 z5 z6).get b.val) =
          lt1 ((permToP7 RPerm).get a.val) ((permToP7 RPerm).get b.val) := by
        intro a b
        have hga : (subRawP7 (rot90 σ) z0 z1 z2 z3 z4 z5 z6).get a.val = (ws (RPerm.val a).val).val := by
          match a with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
            simp only [subRawP7, P7.get, z0, z1, z2, z3, z4, z5, z6, e, rot90_spec]; rfl
        have hgb : (subRawP7 (rot90 σ) z0 z1 z2 z3 z4 z5 z6).get b.val = (ws (RPerm.val b).val).val := by
          match b with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
            simp only [subRawP7, P7.get, z0, z1, z2, z3, z4, z5, z6, e, rot90_spec]; rfl
        have hra : (permToP7 RPerm).get a.val = (RPerm.val a).val := by
          match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
        have hrb : (permToP7 RPerm).get b.val = (RPerm.val b).val := by
          match b with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
        rw [hga, hgb, hra, hrb]
        unfold lt1
        have hwiff : (ws (RPerm.val b).val).val < (ws (RPerm.val a).val).val ↔
                     (RPerm.val b).val < (RPerm.val a).val := by
          constructor
          · intro hlt
            by_cases h : (RPerm.val b).val < (RPerm.val a).val
            · exact h
            · by_cases heq : RPerm.val b = RPerm.val a
              · rw [heq] at hlt; omega
              · have hgt : (RPerm.val a).val < (RPerm.val b).val := by
                  have : (RPerm.val b).val ≠ (RPerm.val a).val := fun hv => heq (Fin.ext hv)
                  omega
                have h2' := hwlt (RPerm.val a) (RPerm.val b) hgt
                rw [hwp_all (RPerm.val a), hwp_all (RPerm.val b)] at hlt; omega
          · intro hlt
            rw [hwp_all (RPerm.val a), hwp_all (RPerm.val b)]
            exact hwlt (RPerm.val b) (RPerm.val a) hlt
        by_cases h : (RPerm.val b).val < (RPerm.val a).val
        · have h' := hwiff.mpr h; simp [h, h']
        · have h' : ¬((ws (RPerm.val b).val).val < (ws (RPerm.val a).val).val) :=
            fun hc => h (hwiff.mp hc)
          simp [h, h']
      exact standardizeP7_eq_of_lt1 _ _ hlt_rz
    · have hnde : ¬ allDistinct7 (e x0) (e x1) (e x2) (e x3) (e x4) (e x5) (e x6) :=
        fun h => hd (hd_iff.mp h)
      rw [if_neg hnde, if_neg hd]
  rw [h1, h2] at h12
  omega

-- ============================================================================
-- 3. Order-7 Averaging of `count2413` & Exact Binomial Identities
-- ============================================================================

private def skip1 (p x : Nat) : Nat := if x < p then x else x + 1

private theorem skip1_le (p x : Nat) : skip1 p x ≤ x + 1 := by
  unfold skip1; split <;> omega

private theorem skip1_ne (p x : Nat) : skip1 p x ≠ p := by
  unfold skip1; split <;> omega

private theorem skip1_eq_of_lt {p q z : Nat} (hpq : q < p) (h : skip1 p z = q) : z = q := by
  unfold skip1 at h; split at h <;> omega

private theorem skip1_lt_iff (p x y : Nat) : skip1 p x < skip1 p y ↔ x < y := by
  unfold skip1; split <;> split <;> omega

private theorem skip1_of_lt {p x : Nat} (h : x < p) : skip1 p x = x := by
  unfold skip1; split <;> omega

private theorem skip1_of_ge {p x : Nat} (h : p ≤ x) : skip1 p x = x + 1 := by
  unfold skip1; split <;> omega

/-- Skip 4 sorted forbidden points `i0 < i1 < i2 < i3` in `Fin n` via an order-preserving map
    `Fin (n - 4) → Fin n`. -/
private def skip4 {n : Nat} (i0 i1 i2 i3 : Fin n) (k : Fin (n - 4)) : Fin n :=
  ⟨skip1 i3.val (skip1 i2.val (skip1 i1.val (skip1 i0.val k.val))), by
    have hk := k.isLt
    have h0 := skip1_le i0.val k.val
    have h1 := skip1_le i1.val (skip1 i0.val k.val)
    have h2 := skip1_le i2.val (skip1 i1.val (skip1 i0.val k.val))
    have h3 := skip1_le i3.val (skip1 i2.val (skip1 i1.val (skip1 i0.val k.val)))
    omega⟩

private def unskip4 {n : Nat} (i0 i1 i2 i3 : Fin n) (x : Fin n)
    (h0 : x ≠ i0) (h1 : x ≠ i1) (h2 : x ≠ i2) (h3 : x ≠ i3)
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) (h23 : i2.val < i3.val) : Fin (n - 4) :=
  ⟨x.val - ((if i0.val < x.val then 1 else 0) + (if i1.val < x.val then 1 else 0) +
            (if i2.val < x.val then 1 else 0) + (if i3.val < x.val then 1 else 0)), by
    have hne0 : x.val ≠ i0.val := fun h => h0 (Fin.ext h)
    have hne1 : x.val ≠ i1.val := fun h => h1 (Fin.ext h)
    have hne2 : x.val ≠ i2.val := fun h => h2 (Fin.ext h)
    have hne3 : x.val ≠ i3.val := fun h => h3 (Fin.ext h)
    have hx := x.isLt; have hi3 := i3.isLt
    by_cases c0 : i0.val < x.val <;> by_cases c1 : i1.val < x.val <;>
    by_cases c2 : i2.val < x.val <;> by_cases c3 : i3.val < x.val <;>
      (simp only [c0, c1, c2, c3, ↓reduceIte]; omega)⟩

/-- Number of strictly increasing 3-tuples `y0 < y1 < y2` in `Fin n` disjoint from `{i0 < i1 < i2 < i3}`
    equals `countInc3 (n - 4)`! -/
theorem count_disj_inc3 {n : Nat} (i0 i1 i2 i3 : Fin n)
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) (h23 : i2.val < i3.val) :
    (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
      if allDistinct7 i0 i1 i2 i3 y0 y1 y2 ∧ y0.val < y1.val ∧ y1.val < y2.val then 1 else 0) =
    (countInc3 (n - 4) : Int) := by
  -- Biject `{y : Fin n | y ∉ {i0, i1, i2, i3}}` with `Fin (n - 4)` via `skip4` / `unskip4`!
  have hskip_ne : ∀ k : Fin (n - 4),
      skip4 i0 i1 i2 i3 k ≠ i0 ∧ skip4 i0 i1 i2 i3 k ≠ i1 ∧
      skip4 i0 i1 i2 i3 k ≠ i2 ∧ skip4 i0 i1 i2 i3 k ≠ i3 := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; have hv := congrArg Fin.val heq; dsimp [skip4] at hv
      have h3 := skip1_eq_of_lt (by omega) hv
      have h2 := skip1_eq_of_lt (by omega) h3
      have h1 := skip1_eq_of_lt h01 h2
      exact skip1_ne i0.val k.val h1
    · intro heq; have hv := congrArg Fin.val heq; dsimp [skip4] at hv
      have h3 := skip1_eq_of_lt (by omega) hv
      have h2 := skip1_eq_of_lt h12 h3
      exact skip1_ne i1.val _ h2
    · intro heq; have hv := congrArg Fin.val heq; dsimp [skip4] at hv
      have h3 := skip1_eq_of_lt h23 hv
      exact skip1_ne i2.val _ h3
    · intro heq; have hv := congrArg Fin.val heq; dsimp [skip4] at hv
      exact skip1_ne i3.val _ hv
  have hskip_lt : ∀ a b : Fin (n - 4), (skip4 i0 i1 i2 i3 a).val < (skip4 i0 i1 i2 i3 b).val ↔ a.val < b.val := by
    intro a b; dsimp [skip4]
    rw [skip1_lt_iff, skip1_lt_iff, skip1_lt_iff, skip1_lt_iff]
  have hskip_unskip : ∀ (x : Fin n) (h0 : x ≠ i0) (h1 : x ≠ i1) (h2 : x ≠ i2) (h3 : x ≠ i3),
      skip4 i0 i1 i2 i3 (unskip4 i0 i1 i2 i3 x h0 h1 h2 h3 h01 h12 h23) = x := by
    intro x h0 h1 h2 h3
    apply Fin.ext; dsimp [skip4, unskip4]
    have hne0 : x.val ≠ i0.val := fun h => h0 (Fin.ext h)
    have hne1 : x.val ≠ i1.val := fun h => h1 (Fin.ext h)
    have hne2 : x.val ≠ i2.val := fun h => h2 (Fin.ext h)
    have hne3 : x.val ≠ i3.val := fun h => h3 (Fin.ext h)
    by_cases c0 : x.val < i0.val
    · have d0 : ¬(i0.val < x.val) := by omega
      have d1 : ¬(i1.val < x.val) := by omega
      have d2 : ¬(i2.val < x.val) := by omega
      have d3 : ¬(i3.val < x.val) := by omega
      simp only [d0, d1, d2, d3, ↓reduceIte]
      have hs0 : skip1 i0.val (x.val - (0 + 0 + 0 + 0)) = x.val := by
        rw [skip1_of_lt (by omega)]; omega
      rw [hs0, skip1_of_lt (p := i1.val) (by omega), skip1_of_lt (p := i2.val) (by omega), skip1_of_lt (p := i3.val) (by omega)]
    · by_cases c1 : x.val < i1.val
      · have d0 : i0.val < x.val := by omega
        have d1 : ¬(i1.val < x.val) := by omega
        have d2 : ¬(i2.val < x.val) := by omega
        have d3 : ¬(i3.val < x.val) := by omega
        simp only [d0, d1, d2, d3, ↓reduceIte]
        have hs0 : skip1 i0.val (x.val - (1 + 0 + 0 + 0)) = x.val := by
          rw [skip1_of_ge (by omega)]; omega
        rw [hs0, skip1_of_lt (p := i1.val) (by omega), skip1_of_lt (p := i2.val) (by omega), skip1_of_lt (p := i3.val) (by omega)]
      · by_cases c2 : x.val < i2.val
        · have d0 : i0.val < x.val := by omega
          have d1 : i1.val < x.val := by omega
          have d2 : ¬(i2.val < x.val) := by omega
          have d3 : ¬(i3.val < x.val) := by omega
          simp only [d0, d1, d2, d3, ↓reduceIte]
          have hs0 : skip1 i0.val (x.val - (1 + 1 + 0 + 0)) = x.val - 1 := by
            rw [skip1_of_ge (by omega)]; omega
          have hs1 : skip1 i1.val (x.val - 1) = x.val := by
            rw [skip1_of_ge (by omega)]; omega
          rw [hs0, hs1, skip1_of_lt (p := i2.val) (by omega), skip1_of_lt (p := i3.val) (by omega)]
        · by_cases c3 : x.val < i3.val
          · have d0 : i0.val < x.val := by omega
            have d1 : i1.val < x.val := by omega
            have d2 : i2.val < x.val := by omega
            have d3 : ¬(i3.val < x.val) := by omega
            simp only [d0, d1, d2, d3, ↓reduceIte]
            have hs0 : skip1 i0.val (x.val - (1 + 1 + 1 + 0)) = x.val - 2 := by
              rw [skip1_of_ge (by omega)]; omega
            have hs1 : skip1 i1.val (x.val - 2) = x.val - 1 := by
              rw [skip1_of_ge (by omega)]; omega
            have hs2 : skip1 i2.val (x.val - 1) = x.val := by
              rw [skip1_of_ge (by omega)]; omega
            rw [hs0, hs1, hs2, skip1_of_lt (p := i3.val) (by omega)]
          · have d0 : i0.val < x.val := by omega
            have d1 : i1.val < x.val := by omega
            have d2 : i2.val < x.val := by omega
            have d3 : i3.val < x.val := by omega
            simp only [d0, d1, d2, d3, ↓reduceIte]
            have hs0 : skip1 i0.val (x.val - (1 + 1 + 1 + 1)) = x.val - 3 := by
              rw [skip1_of_ge (by omega)]; omega
            have hs1 : skip1 i1.val (x.val - 3) = x.val - 2 := by
              rw [skip1_of_ge (by omega)]; omega
            have hs2 : skip1 i2.val (x.val - 2) = x.val - 1 := by
              rw [skip1_of_ge (by omega)]; omega
            have hs3 : skip1 i3.val (x.val - 1) = x.val := by
              rw [skip1_of_ge (by omega)]; omega
            rw [hs0, hs1, hs2, hs3]
  have hsum_drop : ∀ (f : Fin n → Int),
      (sumInt n fun y => if y ≠ i0 ∧ y ≠ i1 ∧ y ≠ i2 ∧ y ≠ i3 then f y else 0) =
      sumInt (n - 4) (fun k => f (skip4 i0 i1 i2 i3 k)) := by
    intro f
    have hexp : ∀ k : Fin (n - 4),
        f (skip4 i0 i1 i2 i3 k) = sumInt n fun y => if y = skip4 i0 i1 i2 i3 k then f y else 0 := by
      intro k
      have h1 : (sumInt n fun y => if y = skip4 i0 i1 i2 i3 k then f y else 0) =
                (sumInt n fun y => if y = skip4 i0 i1 i2 i3 k then f (skip4 i0 i1 i2 i3 k) else 0) := by
        apply sumInt_congr; intro y; by_cases hy : y = skip4 i0 i1 i2 i3 k
        · subst hy; simp
        · simp [hy]
      rw [h1, sumInt_single]
    rw [sumInt_congr hexp, sumInt_swap]
    apply sumInt_congr; intro y
    by_cases hy : y ≠ i0 ∧ y ≠ i1 ∧ y ≠ i2 ∧ y ≠ i3
    · rw [if_pos hy]
      let k0 := unskip4 i0 i1 i2 i3 y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 h01 h12 h23
      have hk0 : skip4 i0 i1 i2 i3 k0 = y := hskip_unskip y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
      have hcon : (sumInt (n - 4) fun k => if y = skip4 i0 i1 i2 i3 k then f y else 0) =
                  (sumInt (n - 4) fun k => if k = k0 then f y else 0) := by
        apply sumInt_congr; intro k
        by_cases hk : k = k0
        · subst hk; simp [hk0]
        · have hne : y ≠ skip4 i0 i1 i2 i3 k := by
            intro heq; apply hk
            have hlt1 := hskip_lt k k0
            have hlt2 := hskip_lt k0 k
            rw [← heq, hk0] at hlt1 hlt2
            exact Fin.ext (by omega)
          simp [hk, hne]
      rw [hcon, sumInt_single]
    · rw [if_neg hy]
      rw [sumInt_congr (g := fun _ => 0)]
      · exact (sumInt_zero (n - 4)).symm
      · intro k
        have hs := hskip_ne k
        have hne : y ≠ skip4 i0 i1 i2 i3 k := fun heq => hy (heq ▸ hs)
        simp [hne]
  -- Apply `hsum_drop` 3 times!
  have hrw : (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
        if allDistinct7 i0 i1 i2 i3 y0 y1 y2 ∧ y0.val < y1.val ∧ y1.val < y2.val then 1 else 0) =
      (sumInt n fun y0 => if y0 ≠ i0 ∧ y0 ≠ i1 ∧ y0 ≠ i2 ∧ y0 ≠ i3 then
       sumInt n fun y1 => if y1 ≠ i0 ∧ y1 ≠ i1 ∧ y1 ≠ i2 ∧ y1 ≠ i3 then
       sumInt n fun y2 => if y2 ≠ i0 ∧ y2 ≠ i1 ∧ y2 ≠ i2 ∧ y2 ≠ i3 then
         if y0.val < y1.val ∧ y1.val < y2.val then (1 : Int) else 0
       else 0 else 0 else 0) := by
    apply sumInt_congr; intro y0
    by_cases hy0 : y0 ≠ i0 ∧ y0 ≠ i1 ∧ y0 ≠ i2 ∧ y0 ≠ i3
    · rw [if_pos hy0]; apply sumInt_congr; intro y1
      by_cases hy1 : y1 ≠ i0 ∧ y1 ≠ i1 ∧ y1 ≠ i2 ∧ y1 ≠ i3
      · rw [if_pos hy1]; apply sumInt_congr; intro y2
        by_cases hy2 : y2 ≠ i0 ∧ y2 ≠ i1 ∧ y2 ≠ i2 ∧ y2 ≠ i3
        · rw [if_pos hy2]
          by_cases hinc : y0.val < y1.val ∧ y1.val < y2.val
          · have hd7 : allDistinct7 i0 i1 i2 i3 y0 y1 y2 := by
              have hne_i : ∀ a b : Fin n, a.val < b.val → a ≠ b := fun a b h heq => by
                have := congrArg Fin.val heq; omega
              exact ⟨hne_i _ _ h01, hne_i _ _ (by omega), hne_i _ _ (by omega),
                     Ne.symm hy0.1, Ne.symm hy1.1, Ne.symm hy2.1,
                     hne_i _ _ h12, hne_i _ _ (by omega), Ne.symm hy0.2.1, Ne.symm hy1.2.1, Ne.symm hy2.2.1,
                     hne_i _ _ h23, Ne.symm hy0.2.2.1, Ne.symm hy1.2.2.1, Ne.symm hy2.2.2.1,
                     Ne.symm hy0.2.2.2, Ne.symm hy1.2.2.2, Ne.symm hy2.2.2.2,
                     hne_i _ _ hinc.1, hne_i _ _ (by omega), hne_i _ _ hinc.2⟩
            simp [hd7, hinc]
          · rw [if_neg hinc, if_neg (fun hc => hinc hc.2)]
        · rw [if_neg hy2, if_neg]
          intro hc
          let ⟨_, _, _, _, _, h0y2, _, _, _, _, h1y2, _, _, _, h2y2, _, _, h3y2, _, _, _⟩ := hc.1
          exact hy2 ⟨Ne.symm h0y2, Ne.symm h1y2, Ne.symm h2y2, Ne.symm h3y2⟩
      · rw [if_neg hy1]; rw [sumInt_congr (g := fun _ => 0)]
        · exact sumInt_zero n
        · intro y2; rw [if_neg]; intro hc
          let ⟨_, _, _, _, h0y1, _, _, _, _, h1y1, _, _, _, h2y1, _, _, h3y1, _, _, _, _⟩ := hc.1
          exact hy1 ⟨Ne.symm h0y1, Ne.symm h1y1, Ne.symm h2y1, Ne.symm h3y1⟩
    · rw [if_neg hy0]; rw [sumInt_congr (g := fun _ => 0)]
      · exact sumInt_zero n
      · intro y1; rw [sumInt_congr (g := fun _ => 0)]
        · exact sumInt_zero n
        · intro y2; rw [if_neg]; intro hc
          let ⟨_, _, _, h0y0, _, _, _, _, h1y0, _, _, _, h2y0, _, _, h3y0, _, _, _, _, _⟩ := hc.1
          exact hy0 ⟨Ne.symm h0y0, Ne.symm h1y0, Ne.symm h2y0, Ne.symm h3y0⟩
  rw [hrw, hsum_drop]
  simp only [hsum_drop, hskip_lt]
  unfold countInc3
  simp only [← sumInt_ofNat]
  apply sumInt_congr; intro k0; apply sumInt_congr; intro k1; apply sumInt_congr; intro k2
  split <;> rfl

/-- Filtered list of the 35 permutations in `S_7` with `π0 < π1 < π2 < π3 ∧ π4 < π5 < π6`. -/
def perms74 : List P7 :=
  allPerms7P7.filter fun π =>
    decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6)

theorem perms74_len : perms74.length = 35 := by decide +kernel

/-- Verify via `decide +kernel` that summing `is2413` over `perms74` equals `count2413P7` on ALL 5,040 `P7`s! -/
private def checkPerms74Count : Bool :=
  allPerms7P7.all fun p =>
    let s := perms74.foldl (fun acc π =>
      acc + if is2413 (p.get π.v0) (p.get π.v1) (p.get π.v2) (p.get π.v3) then 1 else 0) 0
    s == count2413P7 p

theorem perms74_eq_count2413P7_all : checkPerms74Count = true := by decide +kernel

theorem sumListInt_filter {α : Type} (l : List α) (pred : α → Bool) (f : α → Int) :
    sumListInt l (fun x => if pred x = true then f x else 0) = sumListInt (l.filter pred) f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [sumListInt_cons, List.filter_cons]
    cases hp : pred a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
    · simp only [↓reduceIte, sumListInt_cons, ih]

/-- **Order-7 Averaging of `count2413`**:
    `∑_{W inc 7} count2413P7 (standardizeP7 (subRawP7 σ W)) = count2413 σ * countInc3 (n - 4)`. -/
theorem sumInc7_count2413 {n : Nat} (σ : Perm n) :
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      (count2413P7 (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)) : Int)) =
    (count2413 σ : Int) * (countInc3 (n - 4) : Int) := by
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun i0 i1 i2 i3 y0 y1 y2 =>
      if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
         is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true ∧
         y0.val < y1.val ∧ y1.val < y2.val
      then 1 else 0
  have hSD := sumDistinct7_eq_sumInc7 G
  -- Evaluate LHS (`sumDistinct7 n G`) = `count2413 σ * countInc3 (n - 4)`!
  have hLHS : sumDistinct7 n G = (count2413 σ : Int) * (countInc3 (n - 4) : Int) := by
    unfold sumDistinct7 G count2413
    rw [← sumInt_ofNat]
    simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i0
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i1
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i2
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i3
    by_cases hc : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                  is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    · rw [if_pos hc]
      have h1 : (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
          if allDistinct7 i0 i1 i2 i3 y0 y1 y2 then
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
               is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true ∧
               y0.val < y1.val ∧ y1.val < y2.val
            then (1 : Int) else 0
          else 0) =
        (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
          if allDistinct7 i0 i1 i2 i3 y0 y1 y2 ∧ y0.val < y1.val ∧ y1.val < y2.val then 1 else 0) := by
        apply sumInt_congr; intro y0; apply sumInt_congr; intro y1; apply sumInt_congr; intro y2
        by_cases hd : allDistinct7 i0 i1 i2 i3 y0 y1 y2 <;> by_cases hy : y0.val < y1.val ∧ y1.val < y2.val
        · simp [hd, hc, hy]
        · simp [hd, hc, hy]
        · simp [hd]
        · simp [hd]
      rw [h1, count_disj_inc3 i0 i1 i2 i3 hc.1 hc.2.1 hc.2.2.1]
      omega
    · rw [if_neg hc]
      have h0 : ∀ y0 y1 y2 : Fin n,
          (if allDistinct7 i0 i1 i2 i3 y0 y1 y2 then
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
               is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true ∧
               y0.val < y1.val ∧ y1.val < y2.val
            then (1 : Int) else 0
           else 0) = 0 := by
        intro y0 y1 y2
        split
        · rw [if_neg]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · rfl
      simp only [h0, sumInt_zero]; omega
  -- Evaluate RHS = `sumInc7 n (fun W => count2413P7 (standardizeP7 (subRawP7 σ W)))`!
  rw [← hLHS, hSD]
  apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
  let p := subRawP7 σ w0 w1 w2 w3 w4 w5 w6
  have hdw := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
  have hdist := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
  let H := subPerm7 σ w0 w1 w2 w3 w4 w5 w6 hdw
  have hp_mem : standardizeP7 p ∈ allPerms7P7 := permToP7_mem_allPerms7P7 H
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
    intro a ha; match a, ha with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  have hcon : ∀ π ∈ allPerms7P7,
      G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
      if decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6) = true then
        (if is2413 ((standardizeP7 p).get π.v0) ((standardizeP7 p).get π.v1)
                   ((standardizeP7 p).get π.v2) ((standardizeP7 p).get π.v3) = true then 1 else 0)
      else 0 := by
    intro π hπ
    have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
    have hlt01 := hpw_lt π.v0 π.v1 hval.1 hval.2.1
    have hlt12 := hpw_lt π.v1 π.v2 hval.2.1 hval.2.2.1
    have hlt23 := hpw_lt π.v2 π.v3 hval.2.2.1 hval.2.2.2.1
    have hlt45 := hpw_lt π.v4 π.v5 hval.2.2.2.2.1 hval.2.2.2.2.2.1
    have hlt56 := hpw_lt π.v5 π.v6 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1
    have hltp := p7_lt_iff_of_standardize p hdist
    have his := is2413_of_lt_iff (hltp π.v2 π.v0 hval.2.2.1 hval.1)
                                 (hltp π.v0 π.v3 hval.1 hval.2.2.2.1)
                                 (hltp π.v3 π.v1 hval.2.2.2.1 hval.2.1)
    dsimp only [G]
    rw [hpg _ hval.1, hpg _ hval.2.1, hpg _ hval.2.2.1, hpg _ hval.2.2.2.1, ← his]
    by_cases hord : π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6
    · simp only [hord, decide_true, ↓reduceIte, hlt01.mpr hord.1, hlt12.mpr hord.2.1,
                 hlt23.mpr hord.2.2.1, hlt45.mpr hord.2.2.2.1, hlt56.mpr hord.2.2.2.2, true_and, and_true]
    · simp only [hord, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg]
      intro hc
      exact hord ⟨hlt01.mp hc.1, hlt12.mp hc.2.1, hlt23.mp hc.2.2.1, hlt45.mp hc.2.2.2.2.1, hlt56.mp hc.2.2.2.2.2⟩
  rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
  have hflt : allPerms7P7.filter (fun π => decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6)) = perms74 := rfl
  rw [hflt]
  have hchk := eq_of_beq ((List.all_eq_true.mp perms74_eq_count2413P7_all) (standardizeP7 p) hp_mem)
  -- Convert `Nat` foldl equality `hchk` to `sumListInt`!
  have hnat_int : ∀ (l : List P7) (f : P7 → Nat),
      sumListInt l (fun π => (f π : Int)) = ((l.foldl (fun acc π => acc + f π) 0 : Nat) : Int) := by
    intro l f
    suffices ∀ (init : Nat) (xs : List P7),
        xs.foldl (fun acc π => acc + (f π : Int)) (init : Int) = ((xs.foldl (fun acc π => acc + f π) init : Nat) : Int) by
      exact this 0 l
    intro init xs
    induction xs generalizing init with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons]
      have hcast : (init : Int) + (f a : Int) = ((init + f a : Nat) : Int) := by omega
      rw [hcast, ih (init + f a)]
  have hf_eq : sumListInt perms74 (fun π => if is2413 ((standardizeP7 p).get π.v0) ((standardizeP7 p).get π.v1)
                                                    ((standardizeP7 p).get π.v2) ((standardizeP7 p).get π.v3) = true
                                            then (1 : Int) else 0) =
               sumListInt perms74 (fun π => ((if is2413 ((standardizeP7 p).get π.v0) ((standardizeP7 p).get π.v1)
                                                        ((standardizeP7 p).get π.v2) ((standardizeP7 p).get π.v3)
                                              then 1 else 0 : Nat) : Int)) := by
    apply sumListInt_congr perms74; intro π _; split <;> rfl
  rw [hf_eq, hnat_int, hchk]

/-- **Exact 7-vs-4 Binomial Identity**: `35 * countInc7 n = countInc4 n * countInc3 (n - 4)`. -/
theorem mul_35_countInc7 (n : Nat) :
    35 * countInc7 n = countInc4 n * countInc3 (n - 4) := by
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun i0 i1 i2 i3 y0 y1 y2 =>
      if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧ y0.val < y1.val ∧ y1.val < y2.val
      then 1 else 0
  have hSD := sumDistinct7_eq_sumInc7 G
  have hLHS : sumDistinct7 n G = (countInc4 n : Int) * (countInc3 (n - 4) : Int) := by
    unfold sumDistinct7 G countInc4
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i0
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i1
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i2
    rw [← sumInt_ofNat]; simp only [← sumInt_mul_right]
    apply sumInt_congr; intro i3
    by_cases hc : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val
    · rw [if_pos hc]
      have h1 : (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
          if allDistinct7 i0 i1 i2 i3 y0 y1 y2 then
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧ y0.val < y1.val ∧ y1.val < y2.val
            then (1 : Int) else 0
          else 0) =
        (sumInt n fun y0 => sumInt n fun y1 => sumInt n fun y2 =>
          if allDistinct7 i0 i1 i2 i3 y0 y1 y2 ∧ y0.val < y1.val ∧ y1.val < y2.val then 1 else 0) := by
        apply sumInt_congr; intro y0; apply sumInt_congr; intro y1; apply sumInt_congr; intro y2
        by_cases hd : allDistinct7 i0 i1 i2 i3 y0 y1 y2 <;> by_cases hy : y0.val < y1.val ∧ y1.val < y2.val <;> simp [hd, hc, hy]
      rw [h1, count_disj_inc3 i0 i1 i2 i3 hc.1 hc.2.1 hc.2.2]; omega
    · rw [if_neg hc]
      have h0 : ∀ y0 y1 y2 : Fin n,
          (if allDistinct7 i0 i1 i2 i3 y0 y1 y2 then
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧ y0.val < y1.val ∧ y1.val < y2.val
            then (1 : Int) else 0 else 0) = 0 := by
        intro y0 y1 y2; split
        · rw [if_neg]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩
        · rfl
      simp only [h0, sumInt_zero]; omega
  have hRHS : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt allPerms7P7 fun π =>
          G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6)) =
      (countInc7 n : Int) * 35 := by
    rw [← sumInc7_const]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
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
    have hcon : ∀ π ∈ allPerms7P7,
        G (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
          (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        if decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6) = true
        then 1 else 0 := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have hlt01 := hpw_lt π.v0 π.v1 hval.1 hval.2.1
      have hlt12 := hpw_lt π.v1 π.v2 hval.2.1 hval.2.2.1
      have hlt23 := hpw_lt π.v2 π.v3 hval.2.2.1 hval.2.2.2.1
      have hlt45 := hpw_lt π.v4 π.v5 hval.2.2.2.2.1 hval.2.2.2.2.2.1
      have hlt56 := hpw_lt π.v5 π.v6 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1
      dsimp only [G]
      by_cases hord : π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6
      · simp [hord, hlt01.mpr hord.1, hlt12.mpr hord.2.1, hlt23.mpr hord.2.2.1,
              hlt45.mpr hord.2.2.2.1, hlt56.mpr hord.2.2.2.2]
      · simp only [hord, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [if_neg]; intro hc
        exact hord ⟨hlt01.mp hc.1, hlt12.mp hc.2.1, hlt23.mp hc.2.2.1, hlt45.mp hc.2.2.2.1, hlt56.mp hc.2.2.2.2⟩
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
    have hflt : allPerms7P7.filter (fun π => decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6)) = perms74 := rfl
    rw [hflt, sumListInt_const, perms74_len]
    omega
  rw [hLHS, hRHS] at hSD
  omega

-- ============================================================================
-- 4. Exact Pascal Formulas: `countInc3 m = choose3 m` and `countInc4 n = choose4 n`
-- ============================================================================

private def countInc1 (n : Nat) : Nat := sumNat n fun _ => 1
private def countInc2 (n : Nat) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => if i0.val < i1.val then 1 else 0

private theorem countInc1_eq (n : Nat) : countInc1 n = n := by
  unfold countInc1; rw [sumNat_const, Nat.mul_one]

private theorem mul2_countInc2 (n : Nat) : 2 * countInc2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold countInc2 at ih ⊢
    simp only [sumNat]
    have hlast : (sumNat m fun i1 => if m < i1.val then 1 else 0) + (if m < m then 1 else 0) = 0 := by
      have h0 : ∀ i1 : Fin m, (if m < i1.val then 1 else 0) = 0 := fun i1 => by
        rw [if_neg]; have := i1.isLt; omega
      rw [sumNat_congr h0, sumNat_zero]; simp
    have hsplit : (sumNat m fun i0 => (sumNat m fun i1 => if i0.val < i1.val then 1 else 0) +
                   (if i0.val < m then 1 else 0)) =
                  (sumNat m fun i0 => sumNat m fun i1 => if i0.val < i1.val then 1 else 0) + m := by
      rw [sumNat_add]
      have h1 : ∀ i0 : Fin m, (if i0.val < m then 1 else 0) = 1 := fun i0 => if_pos i0.isLt
      rw [sumNat_congr h1, sumNat_const, Nat.mul_one]
    have hsimp : ∀ i0 : Fin m, i0.castSucc.val = i0.val := fun _ => rfl
    simp only [hsimp]
    rw [hlast, hsplit]
    have hsucc : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => rfl
      | succ k =>
        have h1 : k + 1 + 1 - 1 = k + 1 := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]
        calc (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by rw [Nat.succ_mul]
          _ = (k + 1) * k + (k + 1) + (k + 1) := by rw [Nat.mul_succ]
          _ = (k + 1) * k + 2 * (k + 1) := by omega
    omega

theorem mul6_countInc3 (n : Nat) : 6 * countInc3 n = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold countInc3 at ih ⊢
    simp only [sumNat]
    have hcs : ∀ i : Fin m, i.castSucc.val = i.val := fun _ => rfl
    simp only [hcs]
    -- Outer `i0 = m`: all `i1 < m` have `¬ (m < i1)`, and `i1 = m` has `¬ (m < m)` -> 0
    have hlast0 : (sumNat m fun i1 => (sumNat m fun i2 => if m < i1.val ∧ i1.val < i2.val then 1 else 0) +
                    (if m < i1.val ∧ i1.val < m then 1 else 0)) +
                  ((sumNat m fun i2 => if m < m ∧ m < i2.val then 1 else 0) +
                    (if m < m ∧ m < m then 1 else 0)) = 0 := by
      have ha : ∀ i1 : Fin m, (sumNat m fun i2 => if m < i1.val ∧ i1.val < i2.val then 1 else 0) +
                  (if m < i1.val ∧ i1.val < m then 1 else 0) = 0 := fun i1 => by
        have h1 : ∀ i2 : Fin m, (if m < i1.val ∧ i1.val < i2.val then 1 else 0) = 0 := fun _ => by
          rw [if_neg]; have := i1.isLt; omega
        rw [sumNat_congr h1, sumNat_zero, if_neg (by have := i1.isLt; omega)]
      have hb : ∀ i2 : Fin m, (if m < m ∧ m < i2.val then 1 else 0) = 0 := fun _ => by rw [if_neg]; omega
      rw [sumNat_congr ha, sumNat_zero, sumNat_congr hb, sumNat_zero]; simp
    have hlast1 : ∀ i0 : Fin m,
        (sumNat m fun i2 => if i0.val < m ∧ m < i2.val then 1 else 0) +
        (if i0.val < m ∧ m < m then 1 else 0) = 0 := fun i0 => by
      have h1 : ∀ i2 : Fin m, (if i0.val < m ∧ m < i2.val then 1 else 0) = 0 := fun i2 => by
        rw [if_neg]; have := i2.isLt; omega
      rw [sumNat_congr h1, sumNat_zero]; simp
    have hstep : (sumNat m fun i0 =>
        (sumNat m fun i1 => (sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) +
          (if i0.val < i1.val ∧ i1.val < m then 1 else 0)) +
        ((sumNat m fun i2 => if i0.val < m ∧ m < i2.val then 1 else 0) +
          (if i0.val < m ∧ m < m then 1 else 0))) =
      (sumNat m fun i0 => sumNat m fun i1 => sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) +
      countInc2 m := by
      have hc : ∀ i0 : Fin m,
          (sumNat m fun i1 => (sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) +
            (if i0.val < i1.val ∧ i1.val < m then 1 else 0)) +
          ((sumNat m fun i2 => if i0.val < m ∧ m < i2.val then 1 else 0) +
            (if i0.val < m ∧ m < m then 1 else 0)) =
          (sumNat m fun i1 => sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) +
          (sumNat m fun i1 => if i0.val < i1.val then 1 else 0) := fun i0 => by
        rw [hlast1 i0, Nat.add_zero, sumNat_add]
        congr 1; apply sumNat_congr; intro i1
        have hi1 := i1.isLt; by_cases h : i0.val < i1.val <;> simp [h, hi1]
      rw [sumNat_congr hc, sumNat_add]; rfl
    rw [hlast0, Nat.add_zero, hstep]
    have h2 := mul2_countInc2 m
    have halg : (m + 1) * (m + 1 - 1) * (m + 1 - 2) = m * (m - 1) * (m - 2) + 3 * (m * (m - 1)) := by
      cases m with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ j =>
          have e1 : j + 1 + 1 + 1 - 1 = j + 2 := by omega
          have e2 : j + 1 + 1 + 1 - 2 = j + 1 := by omega
          have e3 : j + 1 + 1 - 1 = j + 1 := by omega
          have e4 : j + 1 + 1 - 2 = j := by omega
          rw [e1, e2, e3, e4]
          calc (j + 1 + 1 + 1) * (j + 2) * (j + 1)
              = (j + 2) * (j + 1) * (j + 3) := by
                have h3 : j + 1 + 1 + 1 = j + 3 := by omega
                rw [h3, Nat.mul_assoc (j + 3), Nat.mul_comm (j + 3)]
            _ = (j + 2) * (j + 1) * j + (j + 2) * (j + 1) * 3 := by rw [Nat.mul_add]
            _ = (j + 1 + 1) * (j + 1) * j + 3 * ((j + 1 + 1) * (j + 1)) := by
                have : j + 1 + 1 = j + 2 := by omega
                rw [this, Nat.mul_comm ((j + 2) * (j + 1)) 3]
    omega

theorem countInc3_eq_choose3 (n : Nat) : countInc3 n = choose3 n := by
  unfold choose3
  have h := mul6_countInc3 n
  omega

theorem mul24_countInc4 (n : Nat) : 24 * countInc4 n = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold countInc4 at ih ⊢
    simp only [sumNat]
    have hcs : ∀ i : Fin m, i.castSucc.val = i.val := fun _ => rfl
    simp only [hcs]
    -- Pascal step: `countInc4 (m + 1) = countInc4 m + countInc3 m`!
    have hz0 : ∀ (a b c d : Nat), (a < b ∧ b < c ∧ c < d → False) →
        (if a < b ∧ b < c ∧ c < d then 1 else 0) = 0 := fun _ _ _ _ h => if_neg h
    have hlast0 : (sumNat m fun i1 => (sumNat m fun i2 => (sumNat m fun i3 =>
          if m < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (if m < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0)) +
          ((sumNat m fun i3 => if m < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
          (if m < i1.val ∧ i1.val < m ∧ m < m then 1 else 0))) +
        ((sumNat m fun i2 => (sumNat m fun i3 => if m < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (if m < m ∧ m < i2.val ∧ i2.val < m then 1 else 0)) +
          ((sumNat m fun i3 => if m < m ∧ m < m ∧ m < i3.val then 1 else 0) +
          (if m < m ∧ m < m ∧ m < m then 1 else 0))) = 0 := by
      have ha : ∀ i1 : Fin m, (sumNat m fun i2 => (sumNat m fun i3 =>
            if m < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
            (if m < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0)) +
            ((sumNat m fun i3 => if m < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
            (if m < i1.val ∧ i1.val < m ∧ m < m then 1 else 0)) = 0 := fun i1 => by
        have h1 : ∀ i2 : Fin m, (sumNat m fun i3 => if m < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
            (if m < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0) = 0 := fun i2 => by
          rw [sumNat_congr (fun i3 => hz0 _ _ _ _ (by have := i1.isLt; omega)), sumNat_zero,
              hz0 _ _ _ _ (by have := i1.isLt; omega)]
        rw [sumNat_congr h1, sumNat_zero,
            sumNat_congr (fun i3 => hz0 _ _ _ _ (by have := i1.isLt; omega)), sumNat_zero,
            hz0 _ _ _ _ (by omega)]
      have hb : ∀ i2 : Fin m, (sumNat m fun i3 => if m < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (if m < m ∧ m < i2.val ∧ i2.val < m then 1 else 0) = 0 := fun i2 => by
        rw [sumNat_congr (fun i3 => hz0 _ _ _ _ (by omega)), sumNat_zero, hz0 _ _ _ _ (by omega)]
      rw [sumNat_congr ha, sumNat_zero, sumNat_congr hb, sumNat_zero,
          sumNat_congr (fun i3 => hz0 _ _ _ _ (by omega)), sumNat_zero, hz0 _ _ _ _ (by omega)]
    have hstep : (sumNat m fun i0 =>
        (sumNat m fun i1 => (sumNat m fun i2 => (sumNat m fun i3 =>
          if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0)) +
          ((sumNat m fun i3 => if i0.val < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
          (if i0.val < i1.val ∧ i1.val < m ∧ m < m then 1 else 0))) +
        ((sumNat m fun i2 => (sumNat m fun i3 => if i0.val < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (if i0.val < m ∧ m < i2.val ∧ i2.val < m then 1 else 0)) +
          ((sumNat m fun i3 => if i0.val < m ∧ m < m ∧ m < i3.val then 1 else 0) +
          (if i0.val < m ∧ m < m ∧ m < m then 1 else 0)))) =
      (sumNat m fun i0 => sumNat m fun i1 => sumNat m fun i2 => sumNat m fun i3 =>
        if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
      countInc3 m := by
      have hc0 : ∀ i0 : Fin m,
          (sumNat m fun i1 => (sumNat m fun i2 => (sumNat m fun i3 =>
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
            (if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0)) +
            ((sumNat m fun i3 => if i0.val < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
            (if i0.val < i1.val ∧ i1.val < m ∧ m < m then 1 else 0))) +
          ((sumNat m fun i2 => (sumNat m fun i3 => if i0.val < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
            (if i0.val < m ∧ m < i2.val ∧ i2.val < m then 1 else 0)) +
            ((sumNat m fun i3 => if i0.val < m ∧ m < m ∧ m < i3.val then 1 else 0) +
            (if i0.val < m ∧ m < m ∧ m < m then 1 else 0))) =
          (sumNat m fun i1 => sumNat m fun i2 => sumNat m fun i3 =>
            if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
          (sumNat m fun i1 => sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) := fun i0 => by
        have htail : (sumNat m fun i2 => (sumNat m fun i3 => if i0.val < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
              (if i0.val < m ∧ m < i2.val ∧ i2.val < m then 1 else 0)) +
              ((sumNat m fun i3 => if i0.val < m ∧ m < m ∧ m < i3.val then 1 else 0) +
              (if i0.val < m ∧ m < m ∧ m < m then 1 else 0)) = 0 := by
          have hb : ∀ i2 : Fin m, (sumNat m fun i3 => if i0.val < m ∧ m < i2.val ∧ i2.val < i3.val then 1 else 0) +
              (if i0.val < m ∧ m < i2.val ∧ i2.val < m then 1 else 0) = 0 := fun i2 => by
            rw [sumNat_congr (fun i3 => hz0 _ _ _ _ (by have := i2.isLt; omega)), sumNat_zero,
                hz0 _ _ _ _ (by have := i2.isLt; omega)]
          rw [sumNat_congr hb, sumNat_zero, sumNat_congr (fun i3 => hz0 _ _ _ _ (by omega)), sumNat_zero,
              hz0 _ _ _ _ (by omega)]
        rw [htail, Nat.add_zero]
        have hmid : ∀ i1 : Fin m,
            (sumNat m fun i2 => (sumNat m fun i3 =>
              if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
              (if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < m then 1 else 0)) +
            ((sumNat m fun i3 => if i0.val < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
            (if i0.val < i1.val ∧ i1.val < m ∧ m < m then 1 else 0)) =
            (sumNat m fun i2 => sumNat m fun i3 =>
              if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0) +
            (sumNat m fun i2 => if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0) := fun i1 => by
          have h0' : (sumNat m fun i3 => if i0.val < i1.val ∧ i1.val < m ∧ m < i3.val then 1 else 0) +
              (if i0.val < i1.val ∧ i1.val < m ∧ m < m then 1 else 0) = 0 := by
            rw [sumNat_congr (fun i3 => hz0 _ _ _ _ (by have := i3.isLt; omega)), sumNat_zero,
                hz0 _ _ _ _ (by omega)]
          rw [h0', Nat.add_zero, sumNat_add]
          congr 1; apply sumNat_congr; intro i2
          have hi2 := i2.isLt; by_cases h : i0.val < i1.val ∧ i1.val < i2.val <;> simp [h, hi2]
        rw [sumNat_congr hmid, sumNat_add]
      rw [sumNat_congr hc0, sumNat_add]; rfl
    rw [hlast0, Nat.add_zero, hstep]
    have h3 := mul6_countInc3 m
    have halg : (m + 1) * (m + 1 - 1) * (m + 1 - 2) * (m + 1 - 3) =
                m * (m - 1) * (m - 2) * (m - 3) + 4 * (m * (m - 1) * (m - 2)) := by
      cases m with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ t =>
            have e1 : t + 1 + 1 + 1 + 1 - 1 = t + 3 := by omega
            have e2 : t + 1 + 1 + 1 + 1 - 2 = t + 2 := by omega
            have e3 : t + 1 + 1 + 1 + 1 - 3 = t + 1 := by omega
            have e4 : t + 1 + 1 + 1 - 1 = t + 2 := by omega
            have e5 : t + 1 + 1 + 1 - 2 = t + 1 := by omega
            have e6 : t + 1 + 1 + 1 - 3 = t := by omega
            have e7 : t + 1 + 1 + 1 + 1 = t + 4 := by omega
            have e8 : t + 1 + 1 + 1 = t + 3 := by omega
            rw [e1, e2, e3, e4, e5, e6, e7, e8]
            calc (t + 4) * (t + 3) * (t + 2) * (t + 1)
                = (t + 3) * (t + 2) * (t + 1) * (t + 4) := by
                  rw [Nat.mul_assoc (t + 4), Nat.mul_assoc (t + 4), Nat.mul_comm (t + 4)]
              _ = (t + 3) * (t + 2) * (t + 1) * t + (t + 3) * (t + 2) * (t + 1) * 4 := by rw [Nat.mul_add]
              _ = (t + 3) * (t + 2) * (t + 1) * t + 4 * ((t + 3) * (t + 2) * (t + 1)) := by
                  rw [Nat.mul_comm ((t + 3) * (t + 2) * (t + 1)) 4]
    omega

theorem countInc4_eq_choose4 (n : Nat) : countInc4 n = choose4 n := by
  unfold choose4
  have h := mul24_countInc4 n
  omega

end Perm2413Record
