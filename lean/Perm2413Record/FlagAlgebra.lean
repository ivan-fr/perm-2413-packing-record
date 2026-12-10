import Perm2413Record.Stationarity

/-!
# Exact Finite-`n` Order-7 Flag-Algebra SOS Overlap Bounds (Tiers `(1,4)`, `(3,5)`, `(5,6)`)

100% pure Lean 4.36.0 core (zero Mathlib, zero permutons, zero Regularity Lemma):
Proves for EVERY `n : Nat` and EVERY `σ : Perm n`:
1. `sumInc7_sos14_ge`: `-(108 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos14Single ∘ std)`
2. `sumInc7_sos35_ge`: `-(140 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos35Single ∘ std)`
3. `sumInc7_sos56_ge`: `-(157 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos56Single ∘ std)`
-/

namespace Perm2413Record

open Perm2413Record.Cert

-- ============================================================================
-- 1. Common Helpers (Bounded Products, List Mapping, Overlap Lemmas)
-- ============================================================================

private theorem mul_abs_le_sq (M x y : Int) (hM : 0 ≤ M) (hx : -M ≤ x ∧ x ≤ M) (hy : -M ≤ y ∧ y ≤ M) :
    -(M * M) ≤ x * y ∧ x * y ≤ M * M := by
  constructor
  · by_cases hx0 : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hy.1 hx0
      have h2 : x * (-M) = -(x * M) := Int.mul_neg x M
      have h3 := Int.mul_le_mul_of_nonneg_right hx.2 hM
      omega
    · have hnx : 0 ≤ -x := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left hy.2 hnx
      have h2 : (-x) * y = -(x * y) := Int.neg_mul x y
      have h3 := Int.mul_le_mul_of_nonneg_right (show -x ≤ M by omega) hM
      omega
  · by_cases hx0 : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hy.2 hx0
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hM
      omega
    · have hnx : 0 ≤ -x := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (show -y ≤ M by omega) hnx
      have h2 : (-x) * (-y) = x * y := Int.neg_mul_neg x y
      have h3 := Int.mul_le_mul_of_nonneg_right (show -x ≤ M by omega) hM
      omega

private theorem sumListInt_map_eq {α β γ : Type} (l1 : List α) (l2 : List β)
    (f1 : α → γ) (f2 : β → γ) (g : γ → Int) (heq : l1.map f1 = l2.map f2) :
    sumListInt l1 (fun x => g (f1 x)) = sumListInt l2 (fun y => g (f2 y)) := by
  have hm : ∀ (δ : Type) (l : List δ) (f : δ → γ),
      sumListInt l (fun x => g (f x)) = sumListInt (l.map f) g := by
    intro δ l f; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, sumListInt_cons, ih]
  rw [hm _ l1 f1, hm _ l2 f2, heq]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h2]; exact Int.mul_nonneg hn hn

private theorem dotVecs_eq_sumListInt (d : Nat) (vecs : List (BTree Int)) (a b : Nat) :
    dotVecs d vecs a b = sumListInt vecs (fun v => BTree.get d v a * BTree.get d v b) := rfl

-- ============================================================================
-- 2. Tier `(1, 4)`: Exact Finite SOS Overlap Bound (`sumInc7_sos14_ge`)
-- ============================================================================

private def perms14Lt : List P7 :=
  allPerms7P7.filter fun π =>
    decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6 ∧ π.v1 < π.v4)

private def insert4NatF (v a0 a1 a2 : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if v < a0 then (v, a0, a1, a2, 0)
  else if v < a1 then (a0, v, a1, a2, 1)
  else if v < a2 then (a0, a1, v, a2, 2)
  else (a0, a1, a2, v, 3)

private def checkPerms14Lt : Bool :=
  (perms14Lt.map fun π =>
    let (ra0, ra1, ra2, ra3, rpa) := insert4NatF π.v0 π.v1 π.v2 π.v3
    let (rb0, rb1, rb2, rb3, rpb) := insert4NatF π.v0 π.v4 π.v5 π.v6
    (ra0, ra1, ra2, ra3, rpa, rb0, rb1, rb2, rb3, rpb)) ==
  (splits14.map fun sp => (sp.ra0, sp.ra1, sp.ra2, sp.ra3, sp.rpa, sp.rb0, sp.rb1, sp.rb2, sp.rb3, sp.rpb))

theorem perms14Lt_eq_splits14 : checkPerms14Lt = true := by decide +kernel

private def val14At {n : Nat} (σ : Perm n) (v : BTree Int) (r a0 a1 a2 : Fin n) : Int :=
  if a0.val < a1.val ∧ a1.val < a2.val ∧ r ≠ a0 ∧ r ≠ a1 ∧ r ≠ a2 then
    let (x0, x1, x2, x3, rp) := insert4 r a0 a1 a2
    BTree.get 7 v (lehmer4 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val * 4 + rp)
  else 0

private theorem sos14_one_vec_ge {n : Nat} (σ : Perm n) (v : BTree Int) (hv : vecBounded v = true) :
    -(9 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      2 * sumListInt splits14 (fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
        let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
        BTree.get 7 v fa * BTree.get 7 v fb)) := by
  let S : Fin n → Int := fun r => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 => val14At σ v r a0 a1 a2
  have hsq : 0 ≤ sumInt n (fun r => S r * S r) := sumInt_nonneg fun r => sq_nonneg (S r)
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r a0 a1 a2 b0 b1 b2 => val14At σ v r a0 a1 a2 * val14At σ v r b0 b1 b2
  -- Split `∑_r S(r)^2 = sumDistinct7 n G + overlap`!
  have hexp : (sumInt n fun r => S r * S r) =
      sumDistinct7 n G +
      (sumInt n fun r => sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
       sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
         if (a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2)
         then G r a0 a1 a2 b0 b1 b2 else 0) := by
    have hmul : ∀ r : Fin n, S r * S r =
        sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
        sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => G r a0 a1 a2 b0 b1 b2 := by
      intro r; dsimp [S, G]
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a0
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a1
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a2
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b0
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b1
      rw [← sumInt_mul_left]
    rw [sumInt_congr hmul]; unfold sumDistinct7; simp only [← sumInt_add]
    apply sumInt_congr; intro r; apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
    apply sumInt_congr; intro b0; apply sumInt_congr; intro b1; apply sumInt_congr; intro b2
    by_cases hG0 : a0.val < a1.val ∧ a1.val < a2.val ∧ r ≠ a0 ∧ r ≠ a1 ∧ r ≠ a2 ∧
                   b0.val < b1.val ∧ b1.val < b2.val ∧ r ≠ b0 ∧ r ≠ b1 ∧ r ≠ b2
    · by_cases hov : a0 = b0 ∨ a0 = b1 ∨ a0 = b2 ∨ a1 = b0 ∨ a1 = b1 ∨ a1 = b2 ∨ a2 = b0 ∨ a2 = b1 ∨ a2 = b2
      · have hnd : ¬ allDistinct7 r a0 a1 a2 b0 b1 b2 := by
          intro hd; cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
        rw [if_neg hnd, if_pos hov]; omega
      · have hd : allDistinct7 r a0 a1 a2 b0 b1 b2 := by
          have hne : ∀ x y : Fin n, x.val < y.val → x ≠ y := fun x y h e => by have := congrArg Fin.val e; omega
          have ha01 := hG0.1; have ha12 := hG0.2.1; have hb01 := hG0.2.2.2.2.2.1; have hb12 := hG0.2.2.2.2.2.2.1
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
    · have hGz : G r a0 a1 a2 b0 b1 b2 = 0 := by
        dsimp [G]; unfold val14At
        by_cases hA : a0.val < a1.val ∧ a1.val < a2.val ∧ r ≠ a0 ∧ r ≠ a1 ∧ r ≠ a2
        · have hB : ¬ (b0.val < b1.val ∧ b1.val < b2.val ∧ r ≠ b0 ∧ r ≠ b1 ∧ r ≠ b2) :=
            fun hb => hG0 ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
          rw [if_neg hB]; omega
        · rw [if_neg hA]; omega
      rw [hGz]; split <;> split <;> omega
  have hM0 : 0 ≤ maxVecBound := by unfold maxVecBound; omega
  have hG_bnd : ∀ r a0 a1 a2 b0 b1 b2, -(maxVecBound * maxVecBound) ≤ G r a0 a1 a2 b0 b1 b2 ∧
      G r a0 a1 a2 b0 b1 b2 ≤ maxVecBound * maxVecBound := by
    have hv_bnd : ∀ r x0 x1 x2, -maxVecBound ≤ val14At σ v r x0 x1 x2 ∧ val14At σ v r x0 x1 x2 ≤ maxVecBound := by
      intro r x0 x1 x2; unfold val14At
      split
      · exact BTree.get_bounded maxVecBound 7 v _ hv
      · exact ⟨by omega, hM0⟩
    intro r a0 a1 a2 b0 b1 b2
    exact mul_abs_le_sq maxVecBound _ _ hM0 (hv_bnd r a0 a1 a2) (hv_bnd r b0 b1 b2)
  have hov := overlap33_bound (maxVecBound * maxVecBound) (Int.mul_nonneg hM0 hM0) G hG_bnd
  -- Split `sumDistinct7 n G` into `a0 < b0` plus `b0 < a0` (= `2 * sumDistinct7 n G_lt` by swapping `A ↔ B`!)
  let GLt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r a0 a1 a2 b0 b1 b2 => if a0.val < b0.val then G r a0 a1 a2 b0 b1 b2 else 0
  have hsym : sumDistinct7 n G = 2 * sumDistinct7 n GLt := by
    let GGt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
      fun r a0 a1 a2 b0 b1 b2 => if b0.val < a0.val then G r a0 a1 a2 b0 b1 b2 else 0
    have hsplit : sumDistinct7 n G = sumDistinct7 n GLt + sumDistinct7 n GGt := by
      unfold sumDistinct7 GLt GGt; simp only [← sumInt_add]
      apply sumInt_congr; intro r; apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
      apply sumInt_congr; intro b0; apply sumInt_congr; intro b1; apply sumInt_congr; intro b2
      by_cases hd : allDistinct7 r a0 a1 a2 b0 b1 b2
      · rw [if_pos hd, if_pos hd, if_pos hd]
        have hne : a0.val ≠ b0.val := fun h => hd.2.2.2.2.2.2.2.2.1 (Fin.ext h)
        by_cases hlt : a0.val < b0.val
        · simp [hlt, show ¬ (b0.val < a0.val) by omega]
        · simp [hlt, show b0.val < a0.val by omega]
      · rw [if_neg hd, if_neg hd, if_neg hd]; omega
    have hswap_eq : sumDistinct7 n GGt = sumDistinct7 n GLt := by
      unfold sumDistinct7 GGt GLt
      apply sumInt_congr; intro r
      -- Swap `(a0, a1, a2)` with `(b0, b1, b2)` using `sumInt_swap`!
      have sw3 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int),
          (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 =>
           sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => F a0 a1 a2 b0 b1 b2) =
          (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 =>
           sumInt n fun a0 => sumInt n fun a1 => sumInt n fun a2 => F a0 a1 a2 b0 b1 b2) := by
        intro F
        have p1 : ∀ a0 a1 : Fin n,
            (sumInt n fun a2 => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => F a0 a1 a2 b0 b1 b2) =
            (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => sumInt n fun a2 => F a0 a1 a2 b0 b1 b2) := by
          intro a0 a1; rw [sumInt_swap]; apply sumInt_congr; intro b0; rw [sumInt_swap]; apply sumInt_congr; intro b1; rw [sumInt_swap]
        have p2 : ∀ a0 : Fin n,
            (sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => sumInt n fun a2 => F a0 a1 a2 b0 b1 b2) =
            (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun b2 => sumInt n fun a1 => sumInt n fun a2 => F a0 a1 a2 b0 b1 b2) := by
          intro a0; rw [sumInt_swap]; apply sumInt_congr; intro b0; rw [sumInt_swap]; apply sumInt_congr; intro b1; rw [sumInt_swap]
        simp only [p1, p2]
        rw [sumInt_swap]; apply sumInt_congr; intro b0; rw [sumInt_swap]; apply sumInt_congr; intro b1; rw [sumInt_swap]
      rw [sw3]
      apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro a2
      apply sumInt_congr; intro b0; apply sumInt_congr; intro b1; apply sumInt_congr; intro b2
      have hd_sw : allDistinct7 r b0 b1 b2 a0 a1 a2 ↔ allDistinct7 r a0 a1 a2 b0 b1 b2 := by
        unfold allDistinct7
        constructor <;> (intro h; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
          first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.1 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      have hG_sw : G r b0 b1 b2 a0 a1 a2 = G r a0 a1 a2 b0 b1 b2 := Int.mul_comm _ _
      by_cases hd : allDistinct7 r a0 a1 a2 b0 b1 b2
      · rw [if_pos (hd_sw.mpr hd), if_pos hd, hG_sw]
      · rw [if_neg (fun h => hd (hd_sw.mp h)), if_neg hd]
    omega
  -- Now convert `sumDistinct7 n GLt` to `sumInc7` via `sumDistinct7_eq_sumInc7` + `perms14Lt_eq_splits14`!
  have hdisj : sumDistinct7 n GLt = sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      sumListInt splits14 fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
        let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
        BTree.get 7 v fa * BTree.get 7 v fb) := by
    rw [sumDistinct7_eq_sumInc7]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    let p := subRawP7 σ w0 w1 w2 w3 w4 w5 w6
    have hdw := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
    have hdist := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
    have hlt := lt1_standardizeP7_nat p hdist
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
        GLt (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        if decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6 ∧ π.v1 < π.v4) = true then
          let (ra0, ra1, ra2, ra3, rpa) := insert4NatF π.v0 π.v1 π.v2 π.v3
          let (rb0, rb1, rb2, rb3, rpb) := insert4NatF π.v0 π.v4 π.v5 π.v6
          BTree.get 7 v (lehmer4 (p.get ra0) (p.get ra1) (p.get ra2) (p.get ra3) * 4 + rpa) *
          BTree.get 7 v (lehmer4 (p.get rb0) (p.get rb1) (p.get rb2) (p.get rb3) * 4 + rpb)
        else 0 := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have h0 := hval.1; have h1 := hval.2.1; have h2 := hval.2.2.1; have h3 := hval.2.2.2.1
      have h4 := hval.2.2.2.2.1; have h5 := hval.2.2.2.2.2.1; have h6 := hval.2.2.2.2.2.2.1
      have hne_w : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b → pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab e; have l1 := hpw_lt a b ha hb; have l2 := hpw_lt b a hb ha; rw [e] at l1 l2; omega
      dsimp only [GLt, G]; unfold val14At
      by_cases hord : π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6 ∧ π.v1 < π.v4
      · rw [if_pos (decide_eq_true hord), if_pos ((hpw_lt _ _ h1 h4).mpr hord.2.2.2.2)]
        have hA : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 :=
          ⟨(hpw_lt _ _ h1 h2).mpr hord.1, (hpw_lt _ _ h2 h3).mpr hord.2.1,
           hne_w _ _ h0 h1 hval.2.2.2.2.2.2.2.1, hne_w _ _ h0 h2 hval.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h3 hval.2.2.2.2.2.2.2.2.2.1⟩
        have hB : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val ∧
                  (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ∧
                  pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 :=
          ⟨(hpw_lt _ _ h4 h5).mpr hord.2.2.1, (hpw_lt _ _ h5 h6).mpr hord.2.2.2.1,
           hne_w _ _ h0 h4 hval.2.2.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h5 hval.2.2.2.2.2.2.2.2.2.2.2.1, hne_w _ _ h0 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        rw [if_pos hA, if_pos hB]
        have hins : ∀ a b c : Nat, a < 7 → b < 7 → c < 7 →
            let (x0, x1, x2, x3, rp) := insert4 (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 a)
                                                (pick7 w0 w1 w2 w3 w4 w5 w6 b) (pick7 w0 w1 w2 w3 w4 w5 w6 c)
            let (y0, y1, y2, y3, rp') := insert4NatF π.v0 a b c
            (σ.val x0).val = p.get y0 ∧ (σ.val x1).val = p.get y1 ∧
            (σ.val x2).val = p.get y2 ∧ (σ.val x3).val = p.get y3 ∧ rp = rp' := by
          intro a b c ha hb hc; unfold insert4 insert4NatF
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
        rw [hiA.1, hiA.2.1, hiA.2.2.1, hiA.2.2.2.1, hiA.2.2.2.2,
            hiB.1, hiB.2.1, hiB.2.2.1, hiB.2.2.2.1, hiB.2.2.2.2]
      · have hnd : ¬(decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6 ∧ π.v1 < π.v4) = true) := by
          rw [decide_eq_true_eq]; exact hord
        rw [if_neg hnd]
        by_cases h14 : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val
        · rw [if_pos h14]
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
              hord ⟨(hpw_lt _ _ h1 h2).mp hA.1, (hpw_lt _ _ h2 h3).mp hA.2.1,
                    (hpw_lt _ _ h4 h5).mp hb.1, (hpw_lt _ _ h5 h6).mp hb.2.1, (hpw_lt _ _ h1 h4).mp h14⟩
            rw [if_neg hB]; omega
          · rw [if_neg hA]; omega
        · rw [if_neg h14]
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
    have hflt : allPerms7P7.filter (fun π => decide (π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v4 < π.v5 ∧ π.v5 < π.v6 ∧ π.v1 < π.v4)) = perms14Lt := rfl
    rw [hflt]
    rw [sumListInt_map_eq perms14Lt splits14 _ _
      (fun t => BTree.get 7 v (lehmer4 (p.get t.1) (p.get t.2.1) (p.get t.2.2.1) (p.get t.2.2.2.1) * 4 + t.2.2.2.2.1) *
                BTree.get 7 v (lehmer4 (p.get t.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.1)
                                       (p.get t.2.2.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.2.2.1) * 4 + t.2.2.2.2.2.2.2.2.2))
      (eq_of_beq perms14Lt_eq_splits14)]
    apply sumListInt_congr splits14; intro sp hmem
    have hsp := of_decide_eq_true ((List.all_eq_true.mp splits14_lt7) sp hmem)
    dsimp only [p] at hlt ⊢
    simp only [lehmer4, hlt _ _ hsp.1 hsp.2.1, hlt _ _ hsp.1 hsp.2.2.1, hlt _ _ hsp.1 hsp.2.2.2.1,
               hlt _ _ hsp.2.1 hsp.2.2.1, hlt _ _ hsp.2.1 hsp.2.2.2.1, hlt _ _ hsp.2.2.1 hsp.2.2.2.1,
               hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.1, hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1,
               hlt _ _ hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.2, hlt _ _ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1,
               hlt _ _ hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2, hlt _ _ hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2]
  rw [sumInc7_mul_left, ← hdisj, ← hsym]
  omega

/-- **Tier `(1, 4)` Total SOS Overlap Bound** (12 vectors):
    `-(108 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos14Single ∘ std)`. -/
theorem sumInc7_sos14_ge {n : Nat} (σ : Perm n) :
    -(108 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
  have hsum_vecs : ∀ (vs : List (BTree Int)), vs.all vecBounded = true →
      -((vs.length : Int) * (9 * (maxVecBound * maxVecBound) * (n : Int) ^ 6)) ≤
      2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt splits14 (fun sp =>
          let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
          let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
          let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
          dotVecs 7 vs fa fb)) := by
    intro vs
    induction vs with
    | nil =>
      intro _
      have h0 : ∀ (p : P7), sumListInt splits14 (fun sp =>
          dotVecs 7 [] (lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa)
                       (lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb)) = 0 := by
        intro p; unfold dotVecs; simp [sumListInt_const]
      simp only [h0, List.length_nil, Int.ofNat_zero, Int.zero_mul, Int.neg_zero]
      have hz : sumInc7 n (fun _ _ _ _ _ _ _ => (0 : Int)) = 0 := by rw [sumInc7_const]; omega
      rw [hz]; omega
    | cons v tl ih =>
      intro hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have h1 := sos14_one_vec_ge σ v hall.1
      have h2 := ih hall.2
      have hsplit : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits14 (fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
            let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
            dotVecs 7 (v :: tl) fa fb)) =
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits14 (fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
            let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
            BTree.get 7 v fa * BTree.get 7 v fb)) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits14 (fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let fa := lehmer4 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) * 4 + sp.rpa
            let fb := lehmer4 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) * 4 + sp.rpb
            dotVecs 7 tl fa fb)) := by
        rw [← sumInc7_add]
        apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 _ _ _ _ _ _
        rw [← sumListInt_add]
        apply sumListInt_congr splits14; intro sp _
        simp only [dotVecs_eq_sumListInt, sumListInt_cons]
      rw [hsplit, Int.mul_add]
      rw [sumInc7_mul_left] at h1
      simp only [List.length_cons]
      have hl : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
      rw [hl, Int.add_mul, Int.one_mul]
      dsimp only at h1 h2 ⊢
      omega
  have h := hsum_vecs blk0Vecs blk0Vecs_bounded
  rw [blk0Vecs_len, show ((12 : Nat) : Int) = 12 from rfl] at h
  have h108 : -((12 : Int) * (9 * (maxVecBound * maxVecBound) * (n : Int) ^ 6)) =
              -(108 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) := by
    rw [← Int.mul_assoc 12, ← Int.mul_assoc 12 9]; rfl
  rw [h108] at h
  exact h

-- ============================================================================
-- 3. Tier `(3, 5)`: Exact Finite SOS Overlap Bound (`sumInc7_sos35_ge`)
-- ============================================================================

private def perms35Lt : List P7 :=
  allPerms7P7.filter fun π =>
    decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6 ∧ π.v3 < π.v5)

private def insNat (x : Nat) : List (Nat × Bool) → List (Nat × Bool)
  | [] => [(x, false)]
  | (y, b) :: tl => if x < y then (x, false) :: (y, b) :: tl else (y, b) :: insNat x tl

private def insFin {n : Nat} (x : Fin n) : List (Fin n × Bool) → List (Fin n × Bool)
  | [] => [(x, false)]
  | (y, b) :: tl => if x.val < y.val then (x, false) :: (y, b) :: tl else (y, b) :: insFin x tl

/-- Sort 5 distinct `Nat`s (r0 < r1 < r2 and a0 < a1) and compute the `C(5, 3)` mask id `0..9`. -/
private def sort5AndMask (r0 r1 r2 a0 a1 : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let s := insNat a1 (insNat a0 [(r0, true), (r1, true), (r2, true)])
  match s with
  | [(x0, b0), (x1, b1), (x2, b2), (x3, b3), (x4, b4)] =>
    let mask := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                (if b3 then 8 else 0) + (if b4 then 16 else 0)
    -- Map 3-bit mask in {7,11,19,13,21,25,14,22,26,28} to lexicographic combinations(5,3) id 0..9!
    let mid :=
      if mask == 7 then 0 else if mask == 11 then 1 else if mask == 19 then 2 else
      if mask == 13 then 3 else if mask == 21 then 4 else if mask == 25 then 5 else
      if mask == 14 then 6 else if mask == 22 then 7 else if mask == 26 then 8 else 9
    (x0, x1, x2, x3, x4, mid)
  | _ => (0, 0, 0, 0, 0, 0)

private def checkPerms35Lt : Bool :=
  (perms35Lt.map fun π =>
    let (ra0, ra1, ra2, ra3, ra4, ma) := sort5AndMask π.v0 π.v1 π.v2 π.v3 π.v4
    let (rb0, rb1, rb2, rb3, rb4, mb) := sort5AndMask π.v0 π.v1 π.v2 π.v5 π.v6
    (π.v0, π.v1, π.v2, ra0, ra1, ra2, ra3, ra4, ma, rb0, rb1, rb2, rb3, rb4, mb)) ==
  (splits35.map fun sp =>
    (sp.r0, sp.r1, sp.r2, sp.ra0, sp.ra1, sp.ra2, sp.ra3, sp.ra4, sp.midA,
     sp.rb0, sp.rb1, sp.rb2, sp.rb3, sp.rb4, sp.midB))

theorem perms35Lt_eq_splits35 : checkPerms35Lt = true := by decide +kernel

/-- Overlap bound for Tier `(3, 5)`: `|∑_{R, a0, a1, b0, b1 : A ∩ B ≠ ∅} F| ≤ 4 * B * n^6`. -/
private theorem overlap22_bound {n : Nat} (B : Int) (hB : 0 ≤ B)
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int)
    (hF : ∀ r0 r1 r2 a0 a1 b0 b1, -B ≤ F r0 r1 r2 a0 a1 b0 b1 ∧ F r0 r1 r2 a0 a1 b0 b1 ≤ B) :
    (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 =>
     sumInt n fun a0 => sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 =>
       if (a0 = b0 ∨ a0 = b1 ∨ a1 = b0 ∨ a1 = b1) then F r0 r1 r2 a0 a1 b0 b1 else 0) ≤
    4 * B * (n : Int) ^ 6 := by
  have hpow6 : ∀ c : Int, (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * c))))) = c * (n : Int) ^ 6 := by
    intro c; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; rw [Int.mul_comm c]; simp [Int.mul_assoc]
  have hkb1 : ∀ (x : Fin n), (sumInt n fun b1 => if x = b1 then B else 0) = B := by
    intro x
    have : (sumInt n fun b1 => if x = b1 then B else 0) = (sumInt n fun b1 => if b1 = x then B else 0) := by
      apply sumInt_congr; intro b1; by_cases h : b1 = x
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this, sumInt_single]
  have hkb0 : ∀ (x : Fin n), (sumInt n fun b0 => sumInt n fun b1 => if x = b0 then B else 0) = (n : Int) * B := by
    intro x
    have : ∀ b0 : Fin n, (sumInt n fun b1 => if x = b0 then B else 0) = if b0 = x then (n : Int) * B else 0 := by
      intro b0; by_cases h : b0 = x
      · subst h; simp [sumInt_const]
      · simp [h, Ne.symm h, sumInt_zero]
    rw [sumInt_congr this, sumInt_single]
  have hsum4 : (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 =>
       sumInt n fun a0 => sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 =>
         (if a0 = b0 then B else 0) + (if a0 = b1 then B else 0) +
         (if a1 = b0 then B else 0) + (if a1 = b1 then B else 0)) = 4 * B * (n : Int) ^ 6 := by
    simp only [sumInt_add]
    simp only [hkb0, hkb1]
    simp only [sumInt_const, hpow6]
    rw [Int.mul_assoc 4 B]; omega
  rw [← hsum4]
  apply sumInt_le; intro r0; apply sumInt_le; intro r1; apply sumInt_le; intro r2
  apply sumInt_le; intro a0; apply sumInt_le; intro a1; apply sumInt_le; intro b0; apply sumInt_le; intro b1
  have hf := (hF r0 r1 r2 a0 a1 b0 b1).2
  have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then B else 0) := fun P _ => by split <;> omega
  have n0 := hnn (a0 = b0); have n1 := hnn (a0 = b1); have n2 := hnn (a1 = b0); have n3 := hnn (a1 = b1)
  by_cases h : a0 = b0 ∨ a0 = b1 ∨ a1 = b0 ∨ a1 = b1
  · rw [if_pos h]
    cases h with
    | inl c => rw [if_pos c]; omega
    | inr h => cases h with
      | inl c => rw [if_pos c]; omega
      | inr h => cases h with
        | inl c => rw [if_pos c]; omega
        | inr c => rw [if_pos c]; omega
  · rw [if_neg h]; omega

/-- Sort 5 `Fin n` elements (r0 < r1 < r2 and a0 < a1) and compute mask id `0..9`. -/
private def sort5Fin {n : Nat} (r0 r1 r2 a0 a1 : Fin n) : Fin n × Fin n × Fin n × Fin n × Fin n × Nat :=
  let s := insFin a1 (insFin a0 [(r0, true), (r1, true), (r2, true)])
  match s with
  | [(x0, b0), (x1, b1), (x2, b2), (x3, b3), (x4, b4)] =>
    let mask := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                (if b3 then 8 else 0) + (if b4 then 16 else 0)
    let mid :=
      if mask == 7 then 0 else if mask == 11 then 1 else if mask == 19 then 2 else
      if mask == 13 then 3 else if mask == 21 then 4 else if mask == 25 then 5 else
      if mask == 14 then 6 else if mask == 22 then 7 else if mask == 26 then 8 else 9
    (x0, x1, x2, x3, x4, mid)
  | _ => (r0, r1, r2, a0, a1, 0)

private def val35At {n : Nat} (σ : Perm n) (s3Target : Nat) (fmap : BTree Nat) (v : BTree Int)
    (r0 r1 r2 a0 a1 : Fin n) : Int :=
  if r0.val < r1.val ∧ r1.val < r2.val ∧ a0.val < a1.val ∧
     a0 ≠ r0 ∧ a0 ≠ r1 ∧ a0 ≠ r2 ∧ a1 ≠ r0 ∧ a1 ≠ r1 ∧ a1 ≠ r2 ∧
     lehmer3 (σ.val r0).val (σ.val r1).val (σ.val r2).val = s3Target then
    let (x0, x1, x2, x3, x4, mid) := sort5Fin r0 r1 r2 a0 a1
    let key := lehmer5 (σ.val x0).val (σ.val x1).val (σ.val x2).val (σ.val x3).val (σ.val x4).val * 10 + mid
    BTree.get 8 v (BTree.get 11 fmap key)
  else 0

private theorem sort5Fin_pick7 {n : Nat} (w0 w1 w2 w3 w4 w5 w6 : Fin n)
    (h01 : w0.val < w1.val) (h12 : w1.val < w2.val) (h23 : w2.val < w3.val)
    (h34 : w3.val < w4.val) (h45 : w4.val < w5.val) (h56 : w5.val < w6.val)
    (r0 r1 r2 a0 a1 : Nat) (hr0 : r0 < 7) (hr1 : r1 < 7) (hr2 : r2 < 7) (ha0 : a0 < 7) (ha1 : a1 < 7) :
    let pw := pick7 w0 w1 w2 w3 w4 w5 w6
    let (x0, x1, x2, x3, x4, m1) := sort5Fin (pw r0) (pw r1) (pw r2) (pw a0) (pw a1)
    let (y0, y1, y2, y3, y4, m2) := sort5AndMask r0 r1 r2 a0 a1
    x0 = pw y0 ∧ x1 = pw y1 ∧ x2 = pw y2 ∧ x3 = pw y3 ∧ x4 = pw y4 ∧ m1 = m2 := by
  have hpw_lt : ∀ a b : Nat, a < 7 → b < 7 → ((pick7 w0 w1 w2 w3 w4 w5 w6 a).val < (pick7 w0 w1 w2 w3 w4 w5 w6 b).val ↔ a < b) := by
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
  let pw := pick7 w0 w1 w2 w3 w4 w5 w6
  have hins : ∀ (x : Nat) (hx : x < 7) (l : List (Nat × Bool)),
      (∀ e ∈ l, e.1 < 7) →
      insFin (pw x) (l.map fun e => (pw e.1, e.2)) = (insNat x l).map (fun e => (pw e.1, e.2)) := by
    intro x hx l hl
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      cases hd with | mk y b =>
      have hy : y < 7 := hl (y, b) (List.Mem.head _)
      have htl : ∀ e ∈ tl, e.1 < 7 := fun e he => hl e (List.Mem.tail _ he)
      simp only [List.map_cons, insFin, insNat]
      by_cases hxy : x < y
      · dsimp only [pw]
        simp only [hxy, (hpw_lt x y hx hy).mpr hxy, ↓reduceIte, List.map_cons]
      · have hnxy : ¬((pw x).val < (pw y).val) := fun h => hxy ((hpw_lt x y hx hy).mp h)
        dsimp only [pw] at hnxy ⊢
        simp only [hxy, hnxy, ↓reduceIte, List.map_cons]
        exact congrArg ((pick7 w0 w1 w2 w3 w4 w5 w6 y, b) :: ·) (ih htl)
  have hlen1 : ∀ (x : Nat) (l : List (Nat × Bool)), (insNat x l).length = l.length + 1 := by
    intro x l; induction l with
    | nil => rfl
    | cons hd tl ih => cases hd with | mk y b => simp only [insNat]; split <;> simp [ih]
  have hmem3 : ∀ e ∈ ([(r0, true), (r1, true), (r2, true)] : List (Nat × Bool)), e.1 < 7 := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    cases he with | inl h => rw [h]; exact hr0 | inr he => cases he with | inl h => rw [h]; exact hr1 | inr h => rw [h]; exact hr2
  have hmem_ins : ∀ (x : Nat), x < 7 → ∀ (l : List (Nat × Bool)), (∀ e ∈ l, e.1 < 7) →
      ∀ e ∈ insNat x l, e.1 < 7 := by
    intro x hx l hl; induction l with
    | nil => intro e he; simp [insNat] at he; rw [he]; exact hx
    | cons hd tl ih =>
      cases hd with | mk y b =>
      intro e he; simp only [insNat] at he
      split at he
      · simp only [List.mem_cons] at he
        cases he with | inl h => rw [h]; exact hx | inr h => exact hl e (List.mem_cons.mpr h)
      · simp only [List.mem_cons] at he
        cases he with | inl h => rw [h]; exact hl (y, b) (List.Mem.head _) | inr h => exact ih (fun e' he' => hl e' (List.Mem.tail _ he')) e h
  unfold sort5Fin sort5AndMask
  have hstep1 := hins a0 ha0 [(r0, true), (r1, true), (r2, true)] hmem3
  have hstep2 := hins a1 ha1 (insNat a0 [(r0, true), (r1, true), (r2, true)]) (hmem_ins a0 ha0 _ hmem3)
  simp only [List.map_cons, List.map_nil] at hstep1
  dsimp only at hstep1 hstep2 ⊢
  rw [hstep1, hstep2]
  have hlen5 : (insNat a1 (insNat a0 [(r0, true), (r1, true), (r2, true)])).length = 5 := by
    rw [hlen1, hlen1]; rfl
  cases hres : insNat a1 (insNat a0 [(r0, true), (r1, true), (r2, true)]) with
  | nil => rw [hres] at hlen5; simp at hlen5
  | cons p0 t1 => cases t1 with
    | nil => rw [hres] at hlen5; simp at hlen5
    | cons p1 t2 => cases t2 with
      | nil => rw [hres] at hlen5; simp at hlen5
      | cons p2 t3 => cases t3 with
        | nil => rw [hres] at hlen5; simp at hlen5
        | cons p3 t4 => cases t4 with
          | nil => rw [hres] at hlen5; simp at hlen5
          | cons p4 t5 => cases t5 with
            | nil =>
              cases p0; cases p1; cases p2; cases p3; cases p4
              simp [pw, List.map_cons, List.map_nil]
            | cons _ _ => rw [hres] at hlen5; simp at hlen5

private theorem sos35_one_vec_ge {n : Nat} (σ : Perm n) (s3Target : Nat) (fmap : BTree Nat)
    (v : BTree Int) (hv : vecBounded v = true) :
    -(4 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      2 * sumListInt splits35 (fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
          let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
          let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
          BTree.get 8 v (BTree.get 11 fmap ka) * BTree.get 8 v (BTree.get 11 fmap kb)
        else 0)) := by
  let S : Fin n → Fin n → Fin n → Int := fun r0 r1 r2 =>
    sumInt n fun a0 => sumInt n fun a1 => val35At σ s3Target fmap v r0 r1 r2 a0 a1
  have hsq : 0 ≤ (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => S r0 r1 r2 * S r0 r1 r2) :=
    sumInt_nonneg fun r0 => sumInt_nonneg fun r1 => sumInt_nonneg fun r2 => sq_nonneg (S r0 r1 r2)
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r0 r1 r2 a0 a1 b0 b1 => val35At σ s3Target fmap v r0 r1 r2 a0 a1 * val35At σ s3Target fmap v r0 r1 r2 b0 b1
  have hexp : (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => S r0 r1 r2 * S r0 r1 r2) =
      sumDistinct7 n G +
      (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 =>
       sumInt n fun a0 => sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 =>
         if (a0 = b0 ∨ a0 = b1 ∨ a1 = b0 ∨ a1 = b1) then G r0 r1 r2 a0 a1 b0 b1 else 0) := by
    have hmul : ∀ r0 r1 r2 : Fin n, S r0 r1 r2 * S r0 r1 r2 =
        sumInt n fun a0 => sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 => G r0 r1 r2 a0 a1 b0 b1 := by
      intro r0 r1 r2; dsimp [S, G]
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a0
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a1
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b0
      rw [← sumInt_mul_left]
    simp only [hmul]; unfold sumDistinct7; simp only [← sumInt_add]
    apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
    apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro b0; apply sumInt_congr; intro b1
    by_cases hG0 : r0.val < r1.val ∧ r1.val < r2.val ∧ a0.val < a1.val ∧ b0.val < b1.val ∧
                   a0 ≠ r0 ∧ a0 ≠ r1 ∧ a0 ≠ r2 ∧ a1 ≠ r0 ∧ a1 ≠ r1 ∧ a1 ≠ r2 ∧
                   b0 ≠ r0 ∧ b0 ≠ r1 ∧ b0 ≠ r2 ∧ b1 ≠ r0 ∧ b1 ≠ r1 ∧ b1 ≠ r2
    · by_cases hov : a0 = b0 ∨ a0 = b1 ∨ a1 = b0 ∨ a1 = b1
      · have hnd : ¬ allDistinct7 r0 r1 r2 a0 a1 b0 b1 := by
          intro hd; cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr hov => cases hov with
          | inl h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | inr h => exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
        rw [if_neg hnd, if_pos hov]; omega
      · have hd : allDistinct7 r0 r1 r2 a0 a1 b0 b1 := by
          have hne : ∀ x y : Fin n, x.val < y.val → x ≠ y := fun x y h e => by have := congrArg Fin.val e; omega
          have hr01 := hG0.1; have hr12 := hG0.2.1; have ha01 := hG0.2.2.1; have hb01 := hG0.2.2.2.1
          exact ⟨hne _ _ hr01, hne _ _ (by omega), Ne.symm hG0.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.1,
                 Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 hne _ _ hr12, Ne.symm hG0.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.1,
                 Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 Ne.symm hG0.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.1,
                 Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                 hne _ _ ha01, fun h => hov (Or.inl h), fun h => hov (Or.inr (Or.inl h)),
                 fun h => hov (Or.inr (Or.inr (Or.inl h))), fun h => hov (Or.inr (Or.inr (Or.inr h))),
                 hne _ _ hb01⟩
        rw [if_pos hd, if_neg hov]; omega
    · have hGz : G r0 r1 r2 a0 a1 b0 b1 = 0 := by
        dsimp [G]; unfold val35At
        by_cases hA : r0.val < r1.val ∧ r1.val < r2.val ∧ a0.val < a1.val ∧
                      a0 ≠ r0 ∧ a0 ≠ r1 ∧ a0 ≠ r2 ∧ a1 ≠ r0 ∧ a1 ≠ r1 ∧ a1 ≠ r2 ∧
                      lehmer3 (σ.val r0).val (σ.val r1).val (σ.val r2).val = s3Target
        · have hB : ¬ (r0.val < r1.val ∧ r1.val < r2.val ∧ b0.val < b1.val ∧
                       b0 ≠ r0 ∧ b0 ≠ r1 ∧ b0 ≠ r2 ∧ b1 ≠ r0 ∧ b1 ≠ r1 ∧ b1 ≠ r2 ∧
                       lehmer3 (σ.val r0).val (σ.val r1).val (σ.val r2).val = s3Target) := fun hb =>
            hG0 ⟨hA.1, hA.2.1, hA.2.2.1, hb.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
                 hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1,
                 hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1⟩
          rw [if_neg hB]; omega
        · rw [if_neg hA]; omega
      rw [hGz]; split <;> split <;> omega
  have hM0 : 0 ≤ maxVecBound := by unfold maxVecBound; omega
  have hG_bnd : ∀ r0 r1 r2 a0 a1 b0 b1, -(maxVecBound * maxVecBound) ≤ G r0 r1 r2 a0 a1 b0 b1 ∧
      G r0 r1 r2 a0 a1 b0 b1 ≤ maxVecBound * maxVecBound := by
    have hv_bnd : ∀ r0 r1 r2 x0 x1, -maxVecBound ≤ val35At σ s3Target fmap v r0 r1 r2 x0 x1 ∧
        val35At σ s3Target fmap v r0 r1 r2 x0 x1 ≤ maxVecBound := by
      intro r0 r1 r2 x0 x1; unfold val35At
      split
      · exact BTree.get_bounded maxVecBound 8 v _ hv
      · exact ⟨by omega, hM0⟩
    intro r0 r1 r2 a0 a1 b0 b1
    exact mul_abs_le_sq maxVecBound _ _ hM0 (hv_bnd r0 r1 r2 a0 a1) (hv_bnd r0 r1 r2 b0 b1)
  have hov := overlap22_bound (maxVecBound * maxVecBound) (Int.mul_nonneg hM0 hM0) G hG_bnd
  let GLt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r0 r1 r2 a0 a1 b0 b1 => if a0.val < b0.val then G r0 r1 r2 a0 a1 b0 b1 else 0
  have hsym : sumDistinct7 n G = 2 * sumDistinct7 n GLt := by
    let GGt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
      fun r0 r1 r2 a0 a1 b0 b1 => if b0.val < a0.val then G r0 r1 r2 a0 a1 b0 b1 else 0
    have hsplit : sumDistinct7 n G = sumDistinct7 n GLt + sumDistinct7 n GGt := by
      unfold sumDistinct7 GLt GGt; simp only [← sumInt_add]
      apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
      apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro b0; apply sumInt_congr; intro b1
      by_cases hd : allDistinct7 r0 r1 r2 a0 a1 b0 b1
      · rw [if_pos hd, if_pos hd, if_pos hd]
        have hne : a0.val ≠ b0.val := fun h => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Fin.ext h)
        by_cases hlt : a0.val < b0.val
        · simp [hlt, show ¬ (b0.val < a0.val) by omega]
        · simp [hlt, show b0.val < a0.val by omega]
      · rw [if_neg hd, if_neg hd, if_neg hd]; omega
    have hswap_eq : sumDistinct7 n GGt = sumDistinct7 n GLt := by
      unfold sumDistinct7 GGt GLt
      apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
      have sw2 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Int),
          (sumInt n fun a0 => sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 => F a0 a1 b0 b1) =
          (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun a0 => sumInt n fun a1 => F a0 a1 b0 b1) := by
        intro F
        have p1 : ∀ a0 : Fin n,
            (sumInt n fun a1 => sumInt n fun b0 => sumInt n fun b1 => F a0 a1 b0 b1) =
            (sumInt n fun b0 => sumInt n fun b1 => sumInt n fun a1 => F a0 a1 b0 b1) := by
          intro a0; rw [sumInt_swap]; apply sumInt_congr; intro b0; rw [sumInt_swap]
        simp only [p1]; rw [sumInt_swap]; apply sumInt_congr; intro b0; rw [sumInt_swap]
      rw [sw2]
      apply sumInt_congr; intro a0; apply sumInt_congr; intro a1; apply sumInt_congr; intro b0; apply sumInt_congr; intro b1
      have hd_sw : allDistinct7 r0 r1 r2 b0 b1 a0 a1 ↔ allDistinct7 r0 r1 r2 a0 a1 b0 b1 := by
        unfold allDistinct7
        constructor <;> (intro h; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
          first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      have hG_sw : G r0 r1 r2 b0 b1 a0 a1 = G r0 r1 r2 a0 a1 b0 b1 := Int.mul_comm _ _
      by_cases hd : allDistinct7 r0 r1 r2 a0 a1 b0 b1
      · rw [if_pos (hd_sw.mpr hd), if_pos hd, hG_sw]
      · rw [if_neg (fun h => hd (hd_sw.mp h)), if_neg hd]
    omega
  have hdisj : sumDistinct7 n GLt = sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      sumListInt splits35 fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
          let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
          let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
          BTree.get 8 v (BTree.get 11 fmap ka) * BTree.get 8 v (BTree.get 11 fmap kb)
        else 0) := by
    rw [sumDistinct7_eq_sumInc7]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    let p := subRawP7 σ w0 w1 w2 w3 w4 w5 w6
    have hdw := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
    have hdist := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
    have hlt := lt1_standardizeP7_nat p hdist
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
        GLt (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        if decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6 ∧ π.v3 < π.v5) = true then
          let (ra0, ra1, ra2, ra3, ra4, ma) := sort5AndMask π.v0 π.v1 π.v2 π.v3 π.v4
          let (rb0, rb1, rb2, rb3, rb4, mb) := sort5AndMask π.v0 π.v1 π.v2 π.v5 π.v6
          if lehmer3 (p.get π.v0) (p.get π.v1) (p.get π.v2) = s3Target then
            let ka := lehmer5 (p.get ra0) (p.get ra1) (p.get ra2) (p.get ra3) (p.get ra4) * 10 + ma
            let kb := lehmer5 (p.get rb0) (p.get rb1) (p.get rb2) (p.get rb3) (p.get rb4) * 10 + mb
            BTree.get 8 v (BTree.get 11 fmap ka) * BTree.get 8 v (BTree.get 11 fmap kb)
          else 0
        else 0 := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have h0 := hval.1; have h1 := hval.2.1; have h2 := hval.2.2.1; have h3 := hval.2.2.2.1
      have h4 := hval.2.2.2.2.1; have h5 := hval.2.2.2.2.2.1; have h6 := hval.2.2.2.2.2.2.1
      have hne_w : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b → pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab e; have l1 := hpw_lt a b ha hb; have l2 := hpw_lt b a hb ha; rw [e] at l1 l2; omega
      dsimp only [GLt, G]; unfold val35At
      by_cases hord : π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6 ∧ π.v3 < π.v5
      · rw [if_pos (decide_eq_true hord), if_pos ((hpw_lt _ _ h3 h5).mpr hord.2.2.2.2)]
        rw [hpg _ h0, hpg _ h1, hpg _ h2]
        by_cases hs3 : lehmer3 (p.get π.v0) (p.get π.v1) (p.get π.v2) = s3Target
        · have hA : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    lehmer3 (p.get π.v0) (p.get π.v1) (p.get π.v2) = s3Target :=
            ⟨(hpw_lt _ _ h0 h1).mpr hord.1, (hpw_lt _ _ h1 h2).mpr hord.2.1, (hpw_lt _ _ h3 h4).mpr hord.2.2.1,
             Ne.symm (hne_w _ _ h0 h3 hval.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h3 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h3 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h0 h4 hval.2.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h4 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h4 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hs3⟩
          have hB : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    lehmer3 (p.get π.v0) (p.get π.v1) (p.get π.v2) = s3Target :=
            ⟨(hpw_lt _ _ h0 h1).mpr hord.1, (hpw_lt _ _ h1 h2).mpr hord.2.1, (hpw_lt _ _ h5 h6).mpr hord.2.2.2.1,
             Ne.symm (hne_w _ _ h0 h5 hval.2.2.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h0 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hs3⟩
          rw [if_pos hA, if_pos hB, if_pos hs3]
          have hsA := sort5Fin_pick7 w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56 π.v0 π.v1 π.v2 π.v3 π.v4 h0 h1 h2 h3 h4
          have hsB := sort5Fin_pick7 w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56 π.v0 π.v1 π.v2 π.v5 π.v6 h0 h1 h2 h5 h6
          dsimp only at hsA hsB ⊢
          rw [hsA.1, hsA.2.1, hsA.2.2.1, hsA.2.2.2.1, hsA.2.2.2.2.1, hsA.2.2.2.2.2,
              hsB.1, hsB.2.1, hsB.2.2.1, hsB.2.2.2.1, hsB.2.2.2.2.1, hsB.2.2.2.2.2]
          have hpg_any : ∀ a : Nat, (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 a)).val = p.get a := by
            intro a; match a with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
          simp only [hpg_any]
        · rw [if_neg hs3, if_neg (fun h => hs3 h.2.2.2.2.2.2.2.2.2)]; omega
      · have hnd : ¬(decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6 ∧ π.v3 < π.v5) = true) := by
          rw [decide_eq_true_eq]; exact hord
        rw [if_neg hnd]
        by_cases h35 : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val
        · rw [if_pos h35]
          by_cases hA : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                        pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                        lehmer3 (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0)).val
                                (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)).val
                                (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2)).val = s3Target
          · have hB : ¬ ((pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                         (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                         (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                         pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                         lehmer3 (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0)).val
                                 (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)).val
                                 (σ.val (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2)).val = s3Target) := fun hb =>
              hord ⟨(hpw_lt _ _ h0 h1).mp hA.1, (hpw_lt _ _ h1 h2).mp hA.2.1,
                    (hpw_lt _ _ h3 h4).mp hA.2.2.1, (hpw_lt _ _ h5 h6).mp hb.2.2.1, (hpw_lt _ _ h3 h5).mp h35⟩
            rw [if_neg hB]; omega
          · rw [if_neg hA]; omega
        · rw [if_neg h35]
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
    have hflt : allPerms7P7.filter (fun π => decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6 ∧ π.v3 < π.v5)) = perms35Lt := rfl
    rw [hflt]
    rw [sumListInt_map_eq perms35Lt splits35 _ _
      (fun t =>
        if lehmer3 (p.get t.1) (p.get t.2.1) (p.get t.2.2.1) = s3Target then
          let ka := lehmer5 (p.get t.2.2.2.1) (p.get t.2.2.2.2.1) (p.get t.2.2.2.2.2.1)
                            (p.get t.2.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.2.1) * 10 + t.2.2.2.2.2.2.2.2.1
          let kb := lehmer5 (p.get t.2.2.2.2.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.2.2.2.2.1)
                            (p.get t.2.2.2.2.2.2.2.2.2.2.2.1) (p.get t.2.2.2.2.2.2.2.2.2.2.2.2.1)
                            (p.get t.2.2.2.2.2.2.2.2.2.2.2.2.2.1) * 10 + t.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          BTree.get 8 v (BTree.get 11 fmap ka) * BTree.get 8 v (BTree.get 11 fmap kb)
        else 0)
      (eq_of_beq perms35Lt_eq_splits35)]
    apply sumListInt_congr splits35; intro sp hmem
    have hsp := of_decide_eq_true ((List.all_eq_true.mp splits35_lt7) sp hmem)
    have hr0 := hsp.1; have hr1 := hsp.2.1; have hr2 := hsp.2.2.1
    have ha0 := hsp.2.2.2.1; have ha1 := hsp.2.2.2.2.1; have ha2 := hsp.2.2.2.2.2.1
    have ha3 := hsp.2.2.2.2.2.2.1; have ha4 := hsp.2.2.2.2.2.2.2.1
    have hb0 := hsp.2.2.2.2.2.2.2.2.1; have hb1 := hsp.2.2.2.2.2.2.2.2.2.1
    have hb2 := hsp.2.2.2.2.2.2.2.2.2.2.1; have hb3 := hsp.2.2.2.2.2.2.2.2.2.2.2.1
    have hb4 := hsp.2.2.2.2.2.2.2.2.2.2.2.2
    have h3 : lehmer3 ((standardizeP7 p).get sp.r0) ((standardizeP7 p).get sp.r1) ((standardizeP7 p).get sp.r2) =
              lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) := by
      unfold lehmer3; rw [hlt _ _ hr0 hr1, hlt _ _ hr0 hr2, hlt _ _ hr1 hr2]
    have h5a : lehmer5 ((standardizeP7 p).get sp.ra0) ((standardizeP7 p).get sp.ra1) ((standardizeP7 p).get sp.ra2)
                       ((standardizeP7 p).get sp.ra3) ((standardizeP7 p).get sp.ra4) =
               lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) := by
      unfold lehmer5
      rw [hlt _ _ ha0 ha1, hlt _ _ ha0 ha2, hlt _ _ ha0 ha3, hlt _ _ ha0 ha4,
          hlt _ _ ha1 ha2, hlt _ _ ha1 ha3, hlt _ _ ha1 ha4, hlt _ _ ha2 ha3, hlt _ _ ha2 ha4, hlt _ _ ha3 ha4]
    have h5b : lehmer5 ((standardizeP7 p).get sp.rb0) ((standardizeP7 p).get sp.rb1) ((standardizeP7 p).get sp.rb2)
                       ((standardizeP7 p).get sp.rb3) ((standardizeP7 p).get sp.rb4) =
               lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) := by
      unfold lehmer5
      rw [hlt _ _ hb0 hb1, hlt _ _ hb0 hb2, hlt _ _ hb0 hb3, hlt _ _ hb0 hb4,
          hlt _ _ hb1 hb2, hlt _ _ hb1 hb3, hlt _ _ hb1 hb4, hlt _ _ hb2 hb3, hlt _ _ hb2 hb4, hlt _ _ hb3 hb4]
    dsimp only; rw [h3, h5a, h5b]
  rw [sumInc7_mul_left, ← hdisj, ← hsym]
  omega

/-- **Tier `(3, 5)` Total SOS Overlap Bound** (14 + 21 = 35 vectors):
    `-(140 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos35Single ∘ std)`. -/
theorem sumInc7_sos35_ge {n : Nat} (σ : Perm n) :
    -(140 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
  have hblk : ∀ (s3Target : Nat) (fmap : BTree Nat) (vs : List (BTree Int)), vs.all vecBounded = true →
      -((vs.length : Int) * (4 * (maxVecBound * maxVecBound) * (n : Int) ^ 6)) ≤
      2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt splits35 fun sp =>
          let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
          if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 vs (BTree.get 11 fmap ka) (BTree.get 11 fmap kb)
          else 0) := by
    intro s3Target fmap vs
    induction vs with
    | nil =>
      intro _
      have h0 : ∀ p : P7, sumListInt splits35 (fun sp =>
          if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 [] (BTree.get 11 fmap ka) (BTree.get 11 fmap kb) else 0) = 0 := by
        intro p; unfold dotVecs
        rw [sumListInt_congr splits35 (g := fun _ => 0) (fun sp _ => by split <;> rfl), sumListInt_const]; omega
      simp only [h0, List.length_nil, Int.ofNat_zero, Int.zero_mul, Int.neg_zero]
      have hz : sumInc7 n (fun _ _ _ _ _ _ _ => (0 : Int)) = 0 := by rw [sumInc7_const]; omega
      rw [hz]; omega
    | cons v tl ih =>
      intro hall; simp only [List.all_cons, Bool.and_eq_true] at hall
      have h1 := sos35_one_vec_ge σ s3Target fmap v hall.1
      have h2 := ih hall.2
      have hsplit : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits35 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
              let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
              let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
              dotVecs 8 (v :: tl) (BTree.get 11 fmap ka) (BTree.get 11 fmap kb)
            else 0) =
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits35 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
              let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
              let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
              BTree.get 8 v (BTree.get 11 fmap ka) * BTree.get 8 v (BTree.get 11 fmap kb)
            else 0) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits35 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = s3Target then
              let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
              let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
              dotVecs 8 tl (BTree.get 11 fmap ka) (BTree.get 11 fmap kb)
            else 0) := by
        rw [← sumInc7_add]; apply sumInc7_congr; intro _ _ _ _ _ _ _ _ _ _ _ _ _
        rw [← sumListInt_add]; apply sumListInt_congr splits35; intro sp _
        dsimp only; split
        · simp only [dotVecs_eq_sumListInt, sumListInt_cons]
        · omega
      rw [hsplit, Int.mul_add]; rw [sumInc7_mul_left] at h1
      simp only [List.length_cons]
      have hl : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
      rw [hl, Int.add_mul, Int.one_mul]; dsimp only at h1 h2 ⊢; omega
  have hb1 := hblk 0 blk1Map blk1Vecs blk1Vecs_bounded
  have hb2 := hblk 1 blk2Map blk2Vecs blk2Vecs_bounded
  rw [blk1Vecs_len, show ((14 : Nat) : Int) = 14 from rfl] at hb1
  rw [blk2Vecs_len, show ((21 : Nat) : Int) = 21 from rfl] at hb2
  have hcomb : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) =
      sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt splits35 fun sp =>
          let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
          if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = 0 then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 blk1Vecs (BTree.get 11 blk1Map ka) (BTree.get 11 blk1Map kb)
          else 0) +
      sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt splits35 fun sp =>
          let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
          if lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) = 1 then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 blk2Vecs (BTree.get 11 blk2Map ka) (BTree.get 11 blk2Map kb)
          else 0) := by
    rw [← sumInc7_add]; apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 _ _ _ _ _ _
    let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
    have h35_sum : sos35Single p =
        sumListInt splits35 (fun sp =>
          let s3 := lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2)
          if s3 == 0 then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 blk1Vecs (BTree.get 11 blk1Map ka) (BTree.get 11 blk1Map kb)
          else if s3 == 1 then
            let ka := lehmer5 (p.get sp.ra0) (p.get sp.ra1) (p.get sp.ra2) (p.get sp.ra3) (p.get sp.ra4) * 10 + sp.midA
            let kb := lehmer5 (p.get sp.rb0) (p.get sp.rb1) (p.get sp.rb2) (p.get sp.rb3) (p.get sp.rb4) * 10 + sp.midB
            dotVecs 8 blk2Vecs (BTree.get 11 blk2Map ka) (BTree.get 11 blk2Map kb)
          else 0) := by
      unfold sos35Single
      apply foldl_eq_sumListInt
      intro acc sp; dsimp only
      by_cases h0 : (lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) == 0) = true
      · simp [h0]
      · by_cases h1 : (lehmer3 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) == 1) = true
        · simp [h0, h1]
        · simp [h0, h1]
    rw [h35_sum, ← sumListInt_add]; apply sumListInt_congr splits35; intro sp _
    dsimp only [p]
    by_cases h0 : lehmer3 ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r0)
                          ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r1)
                          ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r2) = 0
    · simp [h0]
    · by_cases h1 : lehmer3 ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r0)
                            ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r1)
                            ((standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)).get sp.r2) = 1
      · simp [h0, h1]
      · simp [h0, h1]
  rw [hcomb, Int.mul_add]
  have h140 : -((14 : Int) * (4 * (maxVecBound * maxVecBound) * (n : Int) ^ 6)) +
              -((21 : Int) * (4 * (maxVecBound * maxVecBound) * (n : Int) ^ 6)) =
              -(140 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) := by
    rw [← Int.mul_assoc 14, ← Int.mul_assoc 14 4, ← Int.mul_assoc 21, ← Int.mul_assoc 21 4,
        show (14 * 4 : Int) = 56 from rfl, show (21 * 4 : Int) = 84 from rfl,
        Int.mul_assoc 56, Int.mul_assoc 84, Int.mul_assoc 140]
    omega
  dsimp only at hb1 hb2 ⊢
  omega

-- ============================================================================
-- 4. Tier `(5, 6)`: Exact Finite SOS Overlap Bound (`sumInc7_sos56_ge`)
-- ============================================================================

private def perms56Lt : List P7 :=
  allPerms7P7.filter fun π =>
    decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6)

private def checkPerms56Lt : Bool :=
  (perms56Lt.map fun π =>
    let up := lt1 π.v5 π.v0 + lt1 π.v5 π.v1 + lt1 π.v5 π.v2 + lt1 π.v5 π.v3 + lt1 π.v5 π.v4
    let vp := lt1 π.v6 π.v0 + lt1 π.v6 π.v1 + lt1 π.v6 π.v2 + lt1 π.v6 π.v3 + lt1 π.v6 π.v4
    (π.v0, π.v1, π.v2, π.v3, π.v4, π.v5, up, π.v6, vp)) ==
  (splits56.map fun sp => (sp.r0, sp.r1, sp.r2, sp.r3, sp.r4, sp.u, sp.uPos, sp.v, sp.vPos))

theorem perms56Lt_eq_splits56 : checkPerms56Lt = true := by decide +kernel

private def val56At {n : Nat} (σ : Perm n) (s5Target : Nat) (v : BTree Int)
    (r0 r1 r2 r3 r4 u : Fin n) : Int :=
  if r0.val < r1.val ∧ r1.val < r2.val ∧ r2.val < r3.val ∧ r3.val < r4.val ∧
     u ≠ r0 ∧ u ≠ r1 ∧ u ≠ r2 ∧ u ≠ r3 ∧ u ≠ r4 ∧
     lehmer5 (σ.val r0).val (σ.val r1).val (σ.val r2).val (σ.val r3).val (σ.val r4).val = s5Target then
    let uPos := lt1 u.val r0.val + lt1 u.val r1.val + lt1 u.val r2.val + lt1 u.val r3.val + lt1 u.val r4.val
    let yu := (σ.val u).val
    let uVal := lt1 yu (σ.val r0).val + lt1 yu (σ.val r1).val + lt1 yu (σ.val r2).val +
                lt1 yu (σ.val r3).val + lt1 yu (σ.val r4).val
    BTree.get 6 v (uPos * 6 + uVal)
  else 0

private theorem sos56_one_vec_ge {n : Nat} (σ : Perm n) (s5Target : Nat) (v : BTree Int) (hv : vecBounded v = true) :
    -((maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      2 * sumListInt splits56 (fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
        if lehmer5 y0 y1 y2 y3 y4 = s5Target then
          let yu := p.get sp.u; let yv := p.get sp.v
          let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
          let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
          BTree.get 6 v (sp.uPos * 6 + uVal) * BTree.get 6 v (sp.vPos * 6 + vVal)
        else 0)) := by
  let S : Fin n → Fin n → Fin n → Fin n → Fin n → Int := fun r0 r1 r2 r3 r4 =>
    sumInt n fun u => val56At σ s5Target v r0 r1 r2 r3 r4 u
  have hsq : 0 ≤ (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => sumInt n fun r3 => sumInt n fun r4 =>
      S r0 r1 r2 r3 r4 * S r0 r1 r2 r3 r4) :=
    sumInt_nonneg fun r0 => sumInt_nonneg fun r1 => sumInt_nonneg fun r2 =>
    sumInt_nonneg fun r3 => sumInt_nonneg fun r4 => sq_nonneg (S r0 r1 r2 r3 r4)
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r0 r1 r2 r3 r4 u w => val56At σ s5Target v r0 r1 r2 r3 r4 u * val56At σ s5Target v r0 r1 r2 r3 r4 w
  have hexp : (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => sumInt n fun r3 => sumInt n fun r4 =>
      S r0 r1 r2 r3 r4 * S r0 r1 r2 r3 r4) =
      sumDistinct7 n G +
      (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => sumInt n fun r3 => sumInt n fun r4 =>
       sumInt n fun u => sumInt n fun w => if u = w then G r0 r1 r2 r3 r4 u w else 0) := by
    have hmul : ∀ r0 r1 r2 r3 r4 : Fin n, S r0 r1 r2 r3 r4 * S r0 r1 r2 r3 r4 =
        sumInt n fun u => sumInt n fun w => G r0 r1 r2 r3 r4 u w := by
      intro r0 r1 r2 r3 r4; dsimp [S, G]
      rw [← sumInt_mul_right]; apply sumInt_congr; intro u
      rw [← sumInt_mul_left]
    simp only [hmul]; unfold sumDistinct7; simp only [← sumInt_add]
    apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
    apply sumInt_congr; intro r3; apply sumInt_congr; intro r4; apply sumInt_congr; intro u; apply sumInt_congr; intro w
    by_cases hG0 : r0.val < r1.val ∧ r1.val < r2.val ∧ r2.val < r3.val ∧ r3.val < r4.val ∧
                   u ≠ r0 ∧ u ≠ r1 ∧ u ≠ r2 ∧ u ≠ r3 ∧ u ≠ r4 ∧
                   w ≠ r0 ∧ w ≠ r1 ∧ w ≠ r2 ∧ w ≠ r3 ∧ w ≠ r4
    · by_cases huw : u = w
      · have hnd : ¬ allDistinct7 r0 r1 r2 r3 r4 u w := fun hd => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 huw
        rw [if_neg hnd, if_pos huw]; omega
      · have hd : allDistinct7 r0 r1 r2 r3 r4 u w := by
          have hne : ∀ x y : Fin n, x.val < y.val → x ≠ y := fun x y h e => by have := congrArg Fin.val e; omega
          have h01 := hG0.1; have h12 := hG0.2.1; have h23 := hG0.2.2.1; have h34 := hG0.2.2.2.1
          exact ⟨hne _ _ h01, hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega),
                 Ne.symm hG0.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.1,
                 hne _ _ h12, hne _ _ (by omega), hne _ _ (by omega),
                 Ne.symm hG0.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.1,
                 hne _ _ h23, hne _ _ (by omega),
                 Ne.symm hG0.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.1,
                 hne _ _ h34,
                 Ne.symm hG0.2.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.1,
                 Ne.symm hG0.2.2.2.2.2.2.2.2.1, Ne.symm hG0.2.2.2.2.2.2.2.2.2.2.2.2.2, huw⟩
        rw [if_pos hd, if_neg huw]; omega
    · have hGz : G r0 r1 r2 r3 r4 u w = 0 := by
        dsimp [G]; unfold val56At
        by_cases hU : r0.val < r1.val ∧ r1.val < r2.val ∧ r2.val < r3.val ∧ r3.val < r4.val ∧
                      u ≠ r0 ∧ u ≠ r1 ∧ u ≠ r2 ∧ u ≠ r3 ∧ u ≠ r4 ∧
                      lehmer5 (σ.val r0).val (σ.val r1).val (σ.val r2).val (σ.val r3).val (σ.val r4).val = s5Target
        · have hW : ¬ (r0.val < r1.val ∧ r1.val < r2.val ∧ r2.val < r3.val ∧ r3.val < r4.val ∧
                       w ≠ r0 ∧ w ≠ r1 ∧ w ≠ r2 ∧ w ≠ r3 ∧ w ≠ r4 ∧
                       lehmer5 (σ.val r0).val (σ.val r1).val (σ.val r2).val (σ.val r3).val (σ.val r4).val = s5Target) := fun hw =>
            hG0 ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1,
                 hU.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1,
                 hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1⟩
          rw [if_neg hW]; omega
        · rw [if_neg hU]; omega
      rw [hGz]; split <;> split <;> omega
  -- Overlap bound (`u = w`): `≤ maxVecBound^2 * n^6`!
  have hM0 : 0 ≤ maxVecBound := by unfold maxVecBound; omega
  have hov : (sumInt n fun r0 => sumInt n fun r1 => sumInt n fun r2 => sumInt n fun r3 => sumInt n fun r4 =>
      sumInt n fun u => sumInt n fun w => if u = w then G r0 r1 r2 r3 r4 u w else 0) ≤
      (maxVecBound * maxVecBound) * (n : Int) ^ 6 := by
    have hle : ∀ r0 r1 r2 r3 r4 u w : Fin n,
        (if u = w then G r0 r1 r2 r3 r4 u w else 0) ≤ (if w = u then maxVecBound * maxVecBound else 0) := by
      intro r0 r1 r2 r3 r4 u w
      by_cases h : u = w
      · subst h; simp only [↓reduceIte]; dsimp [G]; unfold val56At
        split
        · exact (mul_abs_le_sq maxVecBound _ _ hM0 (BTree.get_bounded maxVecBound 6 v _ hv)
                                                   (BTree.get_bounded maxVecBound 6 v _ hv)).2
        · exact Int.mul_nonneg hM0 hM0
      · simp [h, Ne.symm h]
    have hs := sumInt_le fun r0 => sumInt_le fun r1 => sumInt_le fun r2 => sumInt_le fun r3 =>
               sumInt_le fun r4 => sumInt_le fun u => sumInt_le fun w => hle r0 r1 r2 r3 r4 u w
    simp only [sumInt_single, sumInt_const] at hs
    have hp6 : (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * (maxVecBound * maxVecBound)))))) =
               (maxVecBound * maxVecBound) * (n : Int) ^ 6 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; rw [Int.mul_comm (maxVecBound * maxVecBound)]; simp [Int.mul_assoc]
    rw [hp6] at hs; exact hs
  -- Symmetry `u < w` vs `w < u`!
  let GLt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
    fun r0 r1 r2 r3 r4 u w => if u.val < w.val then G r0 r1 r2 r3 r4 u w else 0
  have hsym : sumDistinct7 n G = 2 * sumDistinct7 n GLt := by
    let GGt : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int :=
      fun r0 r1 r2 r3 r4 u w => if w.val < u.val then G r0 r1 r2 r3 r4 u w else 0
    have hsplit : sumDistinct7 n G = sumDistinct7 n GLt + sumDistinct7 n GGt := by
      unfold sumDistinct7 GLt GGt; simp only [← sumInt_add]
      apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
      apply sumInt_congr; intro r3; apply sumInt_congr; intro r4; apply sumInt_congr; intro u; apply sumInt_congr; intro w
      by_cases hd : allDistinct7 r0 r1 r2 r3 r4 u w
      · rw [if_pos hd, if_pos hd, if_pos hd]
        have hne : u.val ≠ w.val := fun h => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext h)
        by_cases hlt : u.val < w.val
        · simp [hlt, show ¬ (w.val < u.val) by omega]
        · simp [hlt, show w.val < u.val by omega]
      · rw [if_neg hd, if_neg hd, if_neg hd]; omega
    have hswap_eq : sumDistinct7 n GGt = sumDistinct7 n GLt := by
      unfold sumDistinct7 GGt GLt
      apply sumInt_congr; intro r0; apply sumInt_congr; intro r1; apply sumInt_congr; intro r2
      apply sumInt_congr; intro r3; apply sumInt_congr; intro r4
      rw [sumInt_swap]
      apply sumInt_congr; intro u; apply sumInt_congr; intro w
      have hd_sw : allDistinct7 r0 r1 r2 r3 r4 w u ↔ allDistinct7 r0 r1 r2 r3 r4 u w := by
        unfold allDistinct7
        constructor <;> (intro h; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
          first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
          exact Ne.symm h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      have hG_sw : G r0 r1 r2 r3 r4 w u = G r0 r1 r2 r3 r4 u w := Int.mul_comm _ _
      by_cases hd : allDistinct7 r0 r1 r2 r3 r4 u w
      · rw [if_pos (hd_sw.mpr hd), if_pos hd, hG_sw]
      · rw [if_neg (fun h => hd (hd_sw.mp h)), if_neg hd]
    omega
  have hdisj : sumDistinct7 n GLt = sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      sumListInt splits56 fun sp =>
        let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
        let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
        if lehmer5 y0 y1 y2 y3 y4 = s5Target then
          let yu := p.get sp.u; let yv := p.get sp.v
          let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
          let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
          BTree.get 6 v (sp.uPos * 6 + uVal) * BTree.get 6 v (sp.vPos * 6 + vVal)
        else 0) := by
    rw [sumDistinct7_eq_sumInc7]
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    let p := subRawP7 σ w0 w1 w2 w3 w4 w5 w6
    have hdw := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
    have hdist := subRawP7_distinct σ w0 w1 w2 w3 w4 w5 w6 hdw
    have hlt := lt1_standardizeP7_nat p hdist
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
        GLt (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4) (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5)
            (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6) =
        if decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6) = true then
          let y0 := p.get π.v0; let y1 := p.get π.v1; let y2 := p.get π.v2; let y3 := p.get π.v3; let y4 := p.get π.v4
          if lehmer5 y0 y1 y2 y3 y4 = s5Target then
            let up := lt1 π.v5 π.v0 + lt1 π.v5 π.v1 + lt1 π.v5 π.v2 + lt1 π.v5 π.v3 + lt1 π.v5 π.v4
            let vp := lt1 π.v6 π.v0 + lt1 π.v6 π.v1 + lt1 π.v6 π.v2 + lt1 π.v6 π.v3 + lt1 π.v6 π.v4
            let yu := p.get π.v5; let yv := p.get π.v6
            let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
            let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
            BTree.get 6 v (up * 6 + uVal) * BTree.get 6 v (vp * 6 + vVal)
          else 0
        else 0 := by
      intro π hπ
      have hval := of_decide_eq_true ((List.all_eq_true.mp allPerms7P7_valid) π hπ)
      have h0 := hval.1; have h1 := hval.2.1; have h2 := hval.2.2.1; have h3 := hval.2.2.2.1
      have h4 := hval.2.2.2.2.1; have h5 := hval.2.2.2.2.2.1; have h6 := hval.2.2.2.2.2.2.1
      have hne_w : ∀ a b : Nat, a < 7 → b < 7 → a ≠ b → pick7 w0 w1 w2 w3 w4 w5 w6 a ≠ pick7 w0 w1 w2 w3 w4 w5 w6 b := by
        intro a b ha hb hab e; have l1 := hpw_lt a b ha hb; have l2 := hpw_lt b a hb ha; rw [e] at l1 l2; omega
      have hlt1_w : ∀ a b : Nat, a < 7 → b < 7 →
          lt1 (pick7 w0 w1 w2 w3 w4 w5 w6 a).val (pick7 w0 w1 w2 w3 w4 w5 w6 b).val = lt1 a b := by
        intro a b ha hb; unfold lt1; by_cases h : b < a
        · have h' := (hpw_lt b a hb ha).mpr h; simp [h, h']
        · have h' : ¬((pick7 w0 w1 w2 w3 w4 w5 w6 b).val < (pick7 w0 w1 w2 w3 w4 w5 w6 a).val) :=
            fun hc => h ((hpw_lt b a hb ha).mp hc)
          simp [h, h']
      dsimp only [GLt, G]; unfold val56At
      by_cases hord : π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6
      · rw [if_pos (decide_eq_true hord), if_pos ((hpw_lt _ _ h5 h6).mpr hord.2.2.2.2)]
        rw [hpg _ h0, hpg _ h1, hpg _ h2, hpg _ h3, hpg _ h4, hpg _ h5, hpg _ h6]
        by_cases hs5 : lehmer5 (p.get π.v0) (p.get π.v1) (p.get π.v2) (p.get π.v3) (p.get π.v4) = s5Target
        · have hU : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v5 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
                    lehmer5 (p.get π.v0) (p.get π.v1) (p.get π.v2) (p.get π.v3) (p.get π.v4) = s5Target :=
            ⟨(hpw_lt _ _ h0 h1).mpr hord.1, (hpw_lt _ _ h1 h2).mpr hord.2.1,
             (hpw_lt _ _ h2 h3).mpr hord.2.2.1, (hpw_lt _ _ h3 h4).mpr hord.2.2.2.1,
             Ne.symm (hne_w _ _ h0 h5 hval.2.2.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h3 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h4 h5 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hs5⟩
          have hW : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                    (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v0 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v1 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v2 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v3 ∧
                    pick7 w0 w1 w2 w3 w4 w5 w6 π.v6 ≠ pick7 w0 w1 w2 w3 w4 w5 w6 π.v4 ∧
                    lehmer5 (p.get π.v0) (p.get π.v1) (p.get π.v2) (p.get π.v3) (p.get π.v4) = s5Target :=
            ⟨(hpw_lt _ _ h0 h1).mpr hord.1, (hpw_lt _ _ h1 h2).mpr hord.2.1,
             (hpw_lt _ _ h2 h3).mpr hord.2.2.1, (hpw_lt _ _ h3 h4).mpr hord.2.2.2.1,
             Ne.symm (hne_w _ _ h0 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.1), Ne.symm (hne_w _ _ h1 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h2 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h3 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
             Ne.symm (hne_w _ _ h4 h6 hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hs5⟩
          rw [if_pos hU, if_pos hW, if_pos hs5]
          rw [hlt1_w _ _ h5 h0, hlt1_w _ _ h5 h1, hlt1_w _ _ h5 h2, hlt1_w _ _ h5 h3, hlt1_w _ _ h5 h4,
              hlt1_w _ _ h6 h0, hlt1_w _ _ h6 h1, hlt1_w _ _ h6 h2, hlt1_w _ _ h6 h3, hlt1_w _ _ h6 h4]
        · rw [if_neg hs5, if_neg (fun h => hs5 h.2.2.2.2.2.2.2.2.2)]; omega
      · have hnd : ¬(decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6) = true) := by
          rw [decide_eq_true_eq]; exact hord
        rw [if_neg hnd]
        by_cases h56' : (pick7 w0 w1 w2 w3 w4 w5 w6 π.v5).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v6).val
        · rw [if_pos h56']
          have hno : ¬ ((pick7 w0 w1 w2 w3 w4 w5 w6 π.v0).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val ∧
                        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v1).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val ∧
                        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v2).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val ∧
                        (pick7 w0 w1 w2 w3 w4 w5 w6 π.v3).val < (pick7 w0 w1 w2 w3 w4 w5 w6 π.v4).val) := fun h =>
            hord ⟨(hpw_lt _ _ h0 h1).mp h.1, (hpw_lt _ _ h1 h2).mp h.2.1,
                  (hpw_lt _ _ h2 h3).mp h.2.2.1, (hpw_lt _ _ h3 h4).mp h.2.2.2, (hpw_lt _ _ h5 h6).mp h56'⟩
          rw [if_neg (fun h => hno ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]; omega
        · rw [if_neg h56']
    rw [sumListInt_congr allPerms7P7 hcon, sumListInt_filter]
    have hflt : allPerms7P7.filter (fun π => decide (π.v0 < π.v1 ∧ π.v1 < π.v2 ∧ π.v2 < π.v3 ∧ π.v3 < π.v4 ∧ π.v5 < π.v6)) = perms56Lt := rfl
    rw [hflt]
    rw [sumListInt_map_eq perms56Lt splits56 _ _
      (fun t =>
        let y0 := p.get t.1; let y1 := p.get t.2.1; let y2 := p.get t.2.2.1; let y3 := p.get t.2.2.2.1; let y4 := p.get t.2.2.2.2.1
        if lehmer5 y0 y1 y2 y3 y4 = s5Target then
          let yu := p.get t.2.2.2.2.2.1; let yv := p.get t.2.2.2.2.2.2.2.1
          let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
          let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
          BTree.get 6 v (t.2.2.2.2.2.2.1 * 6 + uVal) * BTree.get 6 v (t.2.2.2.2.2.2.2.2 * 6 + vVal)
        else 0)
      (eq_of_beq perms56Lt_eq_splits56)]
    apply sumListInt_congr splits56; intro sp hmem
    have hsp := of_decide_eq_true ((List.all_eq_true.mp splits56_lt7) sp hmem)
    have hr0 := hsp.1; have hr1 := hsp.2.1; have hr2 := hsp.2.2.1; have hr3 := hsp.2.2.2.1; have hr4 := hsp.2.2.2.2.1
    have hu := hsp.2.2.2.2.2.1; have hv' := hsp.2.2.2.2.2.2
    have h5 : lehmer5 ((standardizeP7 p).get sp.r0) ((standardizeP7 p).get sp.r1) ((standardizeP7 p).get sp.r2)
                      ((standardizeP7 p).get sp.r3) ((standardizeP7 p).get sp.r4) =
              lehmer5 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) (p.get sp.r3) (p.get sp.r4) := by
      unfold lehmer5
      rw [hlt _ _ hr0 hr1, hlt _ _ hr0 hr2, hlt _ _ hr0 hr3, hlt _ _ hr0 hr4,
          hlt _ _ hr1 hr2, hlt _ _ hr1 hr3, hlt _ _ hr1 hr4, hlt _ _ hr2 hr3, hlt _ _ hr2 hr4, hlt _ _ hr3 hr4]
    dsimp only
    rw [h5, hlt _ _ hu hr0, hlt _ _ hu hr1, hlt _ _ hu hr2, hlt _ _ hu hr3, hlt _ _ hu hr4,
        hlt _ _ hv' hr0, hlt _ _ hv' hr1, hlt _ _ hv' hr2, hlt _ _ hv' hr3, hlt _ _ hv' hr4]
  rw [sumInc7_mul_left, ← hdisj, ← hsym]
  omega

private def seqN (k : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => k :: seqN (k + 1) m

/-- **Tier `(5, 6)` Total SOS Overlap Bound** (157 vectors across 30 active sigma types):
    `-(157 * maxVecBound^2 * n^6) ≤ 2 * sumInc7 n (sos56Single ∘ std)`. -/
theorem sumInc7_sos56_ge {n : Nat} (σ : Perm n) :
    -(157 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
    2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
  -- Sum over all `sc ∈ List.range 120`!
  have hone_sc : ∀ (sc : Nat) (vs : List (BTree Int)), vs.all vecBounded = true →
      -((vs.length : Int) * ((maxVecBound * maxVecBound) * (n : Int) ^ 6)) ≤
      2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt splits56 fun sp =>
          let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
          let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
          if lehmer5 y0 y1 y2 y3 y4 = sc then
            let yu := p.get sp.u; let yv := p.get sp.v
            let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
            let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
            dotVecs 6 vs (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
          else 0) := by
    intro sc vs; induction vs with
    | nil =>
      intro _
      have h0 : ∀ p : P7, sumListInt splits56 (fun sp =>
          let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
          if lehmer5 y0 y1 y2 y3 y4 = sc then
            let yu := p.get sp.u; let yv := p.get sp.v
            let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
            let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
            dotVecs 6 [] (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal) else 0) = 0 := by
        intro p; unfold dotVecs
        rw [sumListInt_congr splits56 (g := fun _ => 0) (fun sp _ => by dsimp only; split <;> rfl), sumListInt_const]; omega
      simp only [h0, List.length_nil, Int.ofNat_zero, Int.zero_mul, Int.neg_zero]
      have hz : sumInc7 n (fun _ _ _ _ _ _ _ => (0 : Int)) = 0 := by rw [sumInc7_const]; omega
      rw [hz]; omega
    | cons v tl ih =>
      intro hall; simp only [List.all_cons, Bool.and_eq_true] at hall
      have h1 := sos56_one_vec_ge σ sc v hall.1
      have h2 := ih hall.2
      have hsplit : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              dotVecs 6 (v :: tl) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
            else 0) =
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              BTree.get 6 v (sp.uPos * 6 + uVal) * BTree.get 6 v (sp.vPos * 6 + vVal)
            else 0) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              dotVecs 6 tl (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
            else 0) := by
        rw [← sumInc7_add]; apply sumInc7_congr; intro _ _ _ _ _ _ _ _ _ _ _ _ _
        rw [← sumListInt_add]; apply sumListInt_congr splits56; intro sp _
        dsimp only; split
        · simp only [dotVecs_eq_sumListInt, sumListInt_cons]
        · omega
      rw [hsplit, Int.mul_add]; rw [sumInc7_mul_left] at h1
      simp only [List.length_cons]
      have hl : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
      rw [hl, Int.add_mul, Int.one_mul]; dsimp only at h1 h2 ⊢; omega
  -- Sum `hone_sc` over `sc ∈ List.range 120`!
  have hall_sc : ∀ l : List Nat,
      -((l.foldl (fun s sc => s + (BTree.get 7 blk56Table sc).length) 0 : Nat) : Int) *
        ((maxVecBound * maxVecBound) * (n : Int) ^ 6) ≤
      2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt l fun sc =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              dotVecs 6 (BTree.get 7 blk56Table sc) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
            else 0) := by
    have hfold : ∀ (l : List Nat) (init : Nat),
        l.foldl (fun s sc => s + (BTree.get 7 blk56Table sc).length) init =
        init + l.foldl (fun s sc => s + (BTree.get 7 blk56Table sc).length) 0 := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + (BTree.get 7 blk56Table a).length), ih ((BTree.get 7 blk56Table a).length)]; omega
    intro l; induction l with
    | nil =>
      simp only [List.foldl_nil, Int.ofNat_zero, Int.neg_zero, Int.zero_mul, sumListInt_nil]
      have hz : sumInc7 n (fun _ _ _ _ _ _ _ => (0 : Int)) = 0 := by rw [sumInc7_const]; omega
      rw [hz]; omega
    | cons sc tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hfold tl]
      have hsc_bnd : (BTree.get 7 blk56Table sc).all vecBounded = true :=
        BTree.all_get (fun vs => vs.all vecBounded) 7 blk56Table sc blk56Table_bounded
      have h1 := hone_sc sc (BTree.get 7 blk56Table sc) hsc_bnd
      have hsplit : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt (sc :: tl) fun c =>
            sumListInt splits56 fun sp =>
              let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
              let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
              if lehmer5 y0 y1 y2 y3 y4 = c then
                let yu := p.get sp.u; let yv := p.get sp.v
                let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
                let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
                dotVecs 6 (BTree.get 7 blk56Table c) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
              else 0) =
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              dotVecs 6 (BTree.get 7 blk56Table sc) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
            else 0) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
          sumListInt tl fun c =>
            sumListInt splits56 fun sp =>
              let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
              let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
              if lehmer5 y0 y1 y2 y3 y4 = c then
                let yu := p.get sp.u; let yv := p.get sp.v
                let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
                let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
                dotVecs 6 (BTree.get 7 blk56Table c) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
              else 0) := by
        rw [← sumInc7_add]; apply sumInc7_congr; intro _ _ _ _ _ _ _ _ _ _ _ _ _; rw [sumListInt_cons]
      rw [hsplit, Int.mul_add]
      rw [Int.natCast_add, Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.neg_mul] at ih
      dsimp only at h1 ih ⊢
      omega
  have h120 := hall_sc (List.range 120)
  have hrank : (List.range 120).foldl (fun s sc => s + (BTree.get 7 blk56Table sc).length) 0 = 157 := blk56TotalRank_eq
  rw [hrank] at h120
  -- Identify the inner `sumListInt (List.range 120)` with `sos56Single`!
  have hleh120 : ∀ a b c d e : Nat, lehmer5 a b c d e < 120 := by
    intro a b c d e; unfold lehmer5 lt1
    split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega
  have hnodup120 : listNodup (List.range 120) := by
    have hmem_ge : ∀ (k m x : Nat), x ∈ seqN k m → k ≤ x := by
      intro k m; induction m generalizing k with
      | zero => intro x h; cases h
      | succ m ih =>
        intro x h; cases h with
        | head => exact Nat.le_refl k
        | tail _ htl => have := ih (k + 1) x htl; omega
    have hnd : ∀ (k m : Nat), listNodup (seqN k m) := by
      intro k m; induction m generalizing k with
      | zero => trivial
      | succ m ih => exact ⟨fun h => by have := hmem_ge (k + 1) m k h; omega, ih (k + 1)⟩
    have hr : List.range 120 = seqN 0 120 := by decide +kernel
    rw [hr]; exact hnd 0 120
  have heq_sos : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
        sumListInt (List.range 120) fun sc =>
          sumListInt splits56 fun sp =>
            let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
            let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
            if lehmer5 y0 y1 y2 y3 y4 = sc then
              let yu := p.get sp.u; let yv := p.get sp.v
              let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
              let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
              dotVecs 6 (BTree.get 7 blk56Table sc) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)
            else 0) =
      sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6))) := by
    apply sumInc7_congr; intro w0 w1 w2 w3 w4 w5 w6 _ _ _ _ _ _
    let p := standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)
    -- Swap `sumListInt (List.range 120)` and `sumListInt splits56`!
    have hsw : ∀ (l1 : List Nat) (l2 : List Split56) (f : Nat → Split56 → Int),
        sumListInt l1 (fun c => sumListInt l2 (fun s => f c s)) =
        sumListInt l2 (fun s => sumListInt l1 (fun c => f c s)) := by
      intro l1 l2 f; induction l1 with
      | nil =>
        rw [sumListInt_nil]
        have : sumListInt l2 (fun _ => (0 : Int)) = 0 := by rw [sumListInt_const]; omega
        exact this.symm
      | cons a tl ih =>
        rw [sumListInt_cons, ih, ← sumListInt_add]
        apply sumListInt_congr l2; intro s _; rw [sumListInt_cons]
    rw [hsw]
    have h56_sum : sos56Single p =
        sumListInt splits56 (fun sp =>
          let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2
          let y3 := p.get sp.r3; let y4 := p.get sp.r4
          let s5 := lehmer5 y0 y1 y2 y3 y4
          let vecs := BTree.get 7 blk56Table s5
          if vecs.isEmpty then 0
          else
            let yu := p.get sp.u; let yv := p.get sp.v
            let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
            let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
            dotVecs 6 vecs (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal)) := by
      unfold sos56Single
      apply foldl_eq_sumListInt
      intro acc sp; dsimp only
      by_cases he : (BTree.get 7 blk56Table (lehmer5 (p.get sp.r0) (p.get sp.r1) (p.get sp.r2) (p.get sp.r3) (p.get sp.r4))).isEmpty = true
      · simp [he]
      · simp [he]
    rw [h56_sum]
    apply sumListInt_congr splits56; intro sp _
    let y0 := p.get sp.r0; let y1 := p.get sp.r1; let y2 := p.get sp.r2; let y3 := p.get sp.r3; let y4 := p.get sp.r4
    let s5 := lehmer5 y0 y1 y2 y3 y4
    let yu := p.get sp.u; let yv := p.get sp.v
    let uVal := lt1 yu y0 + lt1 yu y1 + lt1 yu y2 + lt1 yu y3 + lt1 yu y4
    let vVal := lt1 yv y0 + lt1 yv y1 + lt1 yv y2 + lt1 yv y3 + lt1 yv y4
    have hcon : ∀ sc ∈ List.range 120,
        (if s5 = sc then dotVecs 6 (BTree.get 7 blk56Table sc) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal) else 0) =
        (if sc = s5 then dotVecs 6 (BTree.get 7 blk56Table s5) (sp.uPos * 6 + uVal) (sp.vPos * 6 + vVal) else 0) := by
      intro sc _; by_cases h : sc = s5
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [sumListInt_congr (List.range 120) hcon,
        sumListInt_single_nodup (List.range 120) s5 _ hnodup120 (List.mem_range.mpr (hleh120 _ _ _ _ _))]
    cases hvs : BTree.get 7 blk56Table s5 with
    | nil =>
      dsimp only [s5, y0, y1, y2, y3, y4, yu, yv, uVal, vVal] at hvs ⊢
      simp [hvs, dotVecs]
    | cons _ _ =>
      dsimp only [s5, y0, y1, y2, y3, y4, yu, yv, uVal, vVal] at hvs ⊢
      simp [hvs]
  rw [heq_sos, show ((157 : Nat) : Int) = 157 from rfl] at h120
  have h157 : -((157 : Int)) * ((maxVecBound * maxVecBound) * (n : Int) ^ 6) =
              -(157 * (maxVecBound * maxVecBound) * (n : Int) ^ 6) := by
    rw [Int.neg_mul, ← Int.mul_assoc 157]
  rw [h157] at h120
  exact h120

end Perm2413Record
