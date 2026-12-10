import Perm2413Record.FlagAlgebra
import Perm2413Record.Cert.AllHosts

/-!
# World-Record Pure-Kernel Lean 4.36.0 Upper Bound on the Packing Density of `2413`

Proves unconditionally in 100% pure Lean 4.36.0 core (zero Mathlib, zero external
axioms, pure-kernel verified, zero permutons, zero Regularity Lemma):

1. `count2413_finite_bound`: For every `n ≥ 7` and every permutation `σ : Perm n`:
     `125000 * count2413 σ * choose3 (n - 4) ≤ 13097 * choose4 n * choose3 (n - 4) + 1500000000 * n ^ 6`.
2. `count2413_density_bound`: For every `n ≥ 12` and every permutation `σ : Perm n`:
     `125000 * count2413 σ ≤ 13097 * choose4 n + 72000000000 * n ^ 3`.
3. `packing_density_2413_beats_2018_record`:
     `∃ N0 : Nat, ∀ n ≥ N0, ∀ σ : Perm n, 100000000 * count2413 σ < 10478046 * choose4 n`,
   strictly beating the 2018 world record `0.10478046` of Sliacan and Stromquist (*DMTCS* 2018).
4. `packing_density_2413_exact_rational_bound`:
     For every rational `epsNum / epsDen > 0`, eventually for all `n ≥ N0` and all `σ : Perm n`,
     `count2413 σ / choose4 n ≤ 13097 / 125000 + epsNum / epsDen` (`13097 / 125000 = 0.104776`).

Author: Ivan Besevic (Independent Researcher).
-/

namespace Perm2413Record

open Perm2413Record.Cert

/-- Explicit finite-order error constant in `count2413_finite_bound`. -/
def C_err_finite : Nat := 1500000000

/-- Explicit finite-order error constant in `count2413_density_bound`. -/
def C_err_density : Nat := 72000000000

/-- Helper: iterated `rot90` action on `sumInc7`! -/
private theorem sumInc7_rotC4 {n : Nat} (k : Nat) (σ : Perm n) (F : P7 → Int) :
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (standardizeP7 (subRawP7 (rotC4 k σ) w0 w1 w2 w3 w4 w5 w6))) =
    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => F (rotC4P7 k (standardizeP7 (subRawP7 σ w0 w1 w2 w3 w4 w5 w6)))) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [rotC4, rotC4P7]
    rw [sumInc7_rot90 (rotC4 k σ) F]
    exact ih (fun p => F (rot90P7 p))

/-- **Main Finite-Order Quantitative Upper Bound (for a maximizer, hence every `σ : Perm n`)**:
    For every `n ≥ 7` and every `σ : Perm n`:
      `125000 * count2413 σ * choose3 (n - 4) ≤ 13097 * choose4 n * choose3 (n - 4) + C_err_finite * n ^ 6`. -/
theorem count2413_finite_bound (n : Nat) (hn : 7 ≤ n) (σ : Perm n) :
    certDen * count2413 σ * choose3 (n - 4) ≤
      certNum * choose4 n * choose3 (n - 4) + C_err_finite * n ^ 6 := by
  -- Pass to a global maximizer `σmax : Perm n` of `count2413`
  let ⟨σmax, hmax⟩ := exists_max_perm n
  suffices hmax_bnd : certDen * count2413 σmax * choose3 (n - 4) ≤
      certNum * choose4 n * choose3 (n - 4) + C_err_finite * n ^ 6 by
    have hle : count2413 σ ≤ count2413 σmax := hmax σ
    have hmul : certDen * count2413 σ * choose3 (n - 4) ≤ certDen * count2413 σmax * choose3 (n - 4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
    exact Nat.le_trans hmul hmax_bnd
  -- Every rotation `rotC4 k σmax` is ALSO a maximizer of `count2413`!
  have hmax_rot : ∀ k : Nat, ∀ σ' : Perm n, count2413 σ' ≤ count2413 (rotC4 k σmax) := fun k σ' => by
    rw [count2413_rotC4]; exact hmax σ'
  -- Step 1: Sum `hostCertLHS (standardizeP7 (subRawP7 σmax W)) ≤ certRHS` over all strictly increasing 7-tuples `W`!
  have hhost_sum : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      hostCertLHS (standardizeP7 (subRawP7 σmax w0 w1 w2 w3 w4 w5 w6))) ≤
      (countInc7 n : Int) * certRHS := by
    rw [← sumInc7_const]
    apply sumInc7_le
    intro w0 w1 w2 w3 w4 w5 w6 h01 h12 h23 h34 h45 h56
    have hd := allDistinct7_of_inc h01 h12 h23 h34 h45 h56
    exact hostCertLHS_le_certRHS (subPerm7 σmax w0 w1 w2 w3 w4 w5 w6 hd)
  -- Step 2: Expand `sumInc7 n (hostCertLHS ∘ std)` into the 5 linear pieces!
  have hexpand : sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 =>
      hostCertLHS (standardizeP7 (subRawP7 σmax w0 w1 w2 w3 w4 w5 w6))) =
      48 * (scaleD * scaleD) * ((count2413 σmax : Int) * (countInc3 (n - 4) : Int)) +
      3 * (2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6)))) +
      2 * (2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
           2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6)))) +
      10 * (2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
            2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
            2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
            2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6)))) +
      3 * scaleD * (sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
                    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
                    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
                    sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6)))) := by
    simp only [sumInc7_rotC4, rotC4P7]
    unfold hostCertLHS
    simp only [sumInc7_add, sumInc7_mul_left]
    rw [sumInc7_count2413 σmax]
    omega
  -- Step 3: Apply the finite SOS overlap bounds & finite stationarity bounds to ALL 4 rotations!
  have hs14_0 := sumInc7_sos14_ge (rotC4 0 σmax)
  have hs14_1 := sumInc7_sos14_ge (rotC4 1 σmax)
  have hs14_2 := sumInc7_sos14_ge (rotC4 2 σmax)
  have hs14_3 := sumInc7_sos14_ge (rotC4 3 σmax)
  have hs35_0 := sumInc7_sos35_ge (rotC4 0 σmax)
  have hs35_1 := sumInc7_sos35_ge (rotC4 1 σmax)
  have hs35_2 := sumInc7_sos35_ge (rotC4 2 σmax)
  have hs35_3 := sumInc7_sos35_ge (rotC4 3 σmax)
  have hs56_0 := sumInc7_sos56_ge (rotC4 0 σmax)
  have hs56_1 := sumInc7_sos56_ge (rotC4 1 σmax)
  have hs56_2 := sumInc7_sos56_ge (rotC4 2 σmax)
  have hs56_3 := sumInc7_sos56_ge (rotC4 3 σmax)
  have hst_0 := sumInc7_statSingle_bound (by omega) (rotC4 0 σmax) (hmax_rot 0)
  have hst_1 := sumInc7_statSingle_bound (by omega) (rotC4 1 σmax) (hmax_rot 1)
  have hst_2 := sumInc7_statSingle_bound (by omega) (rotC4 2 σmax) (hmax_rot 2)
  have hst_3 := sumInc7_statSingle_bound (by omega) (rotC4 3 σmax) (hmax_rot 3)
  -- Combine all bounds with exact integer constants!
  have hcomb_int :
      48 * (scaleD * scaleD) * ((count2413 σmax : Int) * (countInc3 (n - 4) : Int)) ≤
      (countInc7 n : Int) * certRHS +
      144000000000000000 * (n : Int) ^ 6 := by
    have hn6 : (0 : Int) ≤ (n : Int) ^ 6 := by
      have : ((n ^ 6 : Nat) : Int) = (n : Int) ^ 6 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Int.pow_succ, Int.pow_zero, Int.natCast_mul, Int.ofNat_one]
      omega
    have herr_num :
        3 * (4 * (108 * (maxVecBound * maxVecBound))) +
        2 * (4 * (140 * (maxVecBound * maxVecBound))) +
        10 * (4 * (157 * (maxVecBound * maxVecBound))) +
        3 * scaleD * (4 * (15 * maxStatBound)) ≤ 144000000000000000 := by
      decide
    have hmul_err :
        (3 * (4 * (108 * (maxVecBound * maxVecBound))) +
         2 * (4 * (140 * (maxVecBound * maxVecBound))) +
         10 * (4 * (157 * (maxVecBound * maxVecBound))) +
         3 * scaleD * (4 * (15 * maxStatBound))) * (n : Int) ^ 6 ≤
        144000000000000000 * (n : Int) ^ 6 :=
      Int.mul_le_mul_of_nonneg_right herr_num hn6
    rw [hexpand] at hhost_sum
    have hs14_tot : -(4 * (108 * (maxVecBound * maxVecBound)) * (n : Int) ^ 6) ≤
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos14Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6))) := by
      rw [Int.mul_assoc 4]; omega
    have hs35_tot : -(4 * (140 * (maxVecBound * maxVecBound)) * (n : Int) ^ 6) ≤
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos35Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6))) := by
      rw [Int.mul_assoc 4]; omega
    have hs56_tot : -(4 * (157 * (maxVecBound * maxVecBound)) * (n : Int) ^ 6) ≤
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        2 * sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => sos56Single (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6))) := by
      rw [Int.mul_assoc 4]; omega
    have hst_tot : -(4 * (15 * maxStatBound) * (n : Int) ^ 6) ≤
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 0 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 1 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 2 σmax) w0 w1 w2 w3 w4 w5 w6))) +
        sumInc7 n (fun w0 w1 w2 w3 w4 w5 w6 => statSingle (standardizeP7 (subRawP7 (rotC4 3 σmax) w0 w1 w2 w3 w4 w5 w6))) := by
      rw [Int.mul_assoc 4]; omega
    have h14s := Int.mul_le_mul_of_nonneg_left hs14_tot (by decide : (0 : Int) ≤ 3)
    have h35s := Int.mul_le_mul_of_nonneg_left hs35_tot (by decide : (0 : Int) ≤ 2)
    have h56s := Int.mul_le_mul_of_nonneg_left hs56_tot (by decide : (0 : Int) ≤ 10)
    have hsts := Int.mul_le_mul_of_nonneg_left hst_tot (by unfold scaleD; omega : (0 : Int) ≤ 3 * scaleD)
    simp only [Int.mul_neg, ← Int.mul_assoc] at h14s h35s h56s hsts
    simp only [Int.add_mul, ← Int.mul_assoc] at hmul_err
    omega
  -- Step 4: Divide by `96000000` and substitute `35 * countInc7 n = choose4 n * choose3 (n - 4)`!
  have hbinom := mul_35_countInc7 n
  rw [countInc4_eq_choose4, countInc3_eq_choose3] at hbinom
  rw [countInc3_eq_choose3] at hcomb_int
  have hrhs_eq : (countInc7 n : Int) * certRHS =
      96000000 * ((certNum : Int) * (choose4 n : Int) * (choose3 (n - 4) : Int)) := by
    have hconst : certRHS = 96000000 * ((certNum : Int) * 35) := by decide
    rw [hconst]
    have hbZ : (35 : Int) * (countInc7 n : Int) = (choose4 n : Int) * (choose3 (n - 4) : Int) := by
      have := congrArg Int.ofNat hbinom
      simpa [Int.natCast_mul] using this
    calc (countInc7 n : Int) * (96000000 * ((certNum : Int) * 35))
        = 96000000 * ((certNum : Int) * ((35 : Int) * (countInc7 n : Int))) := by
          rw [Int.mul_left_comm (countInc7 n : Int) 96000000,
              Int.mul_left_comm (countInc7 n : Int) (certNum : Int),
              Int.mul_comm (countInc7 n : Int) 35]
      _ = 96000000 * ((certNum : Int) * ((choose4 n : Int) * (choose3 (n - 4) : Int))) := by rw [hbZ]
      _ = 96000000 * ((certNum : Int) * (choose4 n : Int) * (choose3 (n - 4) : Int)) := by rw [Int.mul_assoc (certNum : Int)]
  have hlhs_eq : 48 * (scaleD * scaleD) * ((count2413 σmax : Int) * (choose3 (n - 4) : Int)) =
      96000000 * ((certDen : Int) * (count2413 σmax : Int) * (choose3 (n - 4) : Int)) := by
    have hc : 48 * (scaleD * scaleD) = 96000000 * (certDen : Int) := by decide
    rw [hc, Int.mul_assoc 96000000, Int.mul_assoc (certDen : Int)]
  have herr_eq : (144000000000000000 : Int) * (n : Int) ^ 6 =
      96000000 * ((C_err_finite : Int) * (n : Int) ^ 6) := by
    have hc : (144000000000000000 : Int) = 96000000 * (C_err_finite : Int) := by decide
    rw [hc, Int.mul_assoc]
  rw [hlhs_eq, hrhs_eq, herr_eq, ← Int.mul_add] at hcomb_int
  have hdiv := Int.le_of_mul_le_mul_left hcomb_int (by decide : (0 : Int) < 96000000)
  have hnat_lhs : ((certDen * count2413 σmax * choose3 (n - 4) : Nat) : Int) =
      (certDen : Int) * (count2413 σmax : Int) * (choose3 (n - 4) : Int) := by
    simp [Int.natCast_mul]
  have hnat_rhs : ((certNum * choose4 n * choose3 (n - 4) + C_err_finite * n ^ 6 : Nat) : Int) =
      (certNum : Int) * (choose4 n : Int) * (choose3 (n - 4) : Int) + (C_err_finite : Int) * (n : Int) ^ 6 := by
    have hp6 : ((n ^ 6 : Nat) : Int) = (n : Int) ^ 6 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Int.pow_succ, Int.pow_zero, Int.natCast_mul, Int.ofNat_one]
    simp only [Int.natCast_add, Int.natCast_mul, hp6]
  omega

/-- Helper: for `n ≥ 12`, `n ^ 3 ≤ 48 * choose3 (n - 4)`. -/
private theorem pow3_le_48_choose3 (n : Nat) (hn : 12 ≤ n) : n ^ 3 ≤ 48 * choose3 (n - 4) := by
  have h6 : 6 * choose3 (n - 4) = (n - 4) * (n - 5) * (n - 6) := by
    rw [← countInc3_eq_choose3, mul6_countInc3 (n - 4)]
    have e1 : n - 4 - 1 = n - 5 := by omega
    have e2 : n - 4 - 2 = n - 6 := by omega
    rw [e1, e2]
  have h1 : n ≤ 2 * (n - 4) := by omega
  have h2 : n ≤ 2 * (n - 5) := by omega
  have h3 : n ≤ 2 * (n - 6) := by omega
  have hmul : n * n * n ≤ (2 * (n - 4)) * (2 * (n - 5)) * (2 * (n - 6)) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hp3 : n ^ 3 = n * n * n := by simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h8 : (2 * (n - 4)) * (2 * (n - 5)) * (2 * (n - 6)) = 8 * ((n - 4) * (n - 5) * (n - 6)) := by
    calc (2 * (n - 4)) * (2 * (n - 5)) * (2 * (n - 6))
        = (2 * 2) * ((n - 4) * (n - 5)) * (2 * (n - 6)) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm (n - 4) 2, ← Nat.mul_assoc 2 2, Nat.mul_assoc (2 * 2)]
      _ = (4 * 2) * ((n - 4) * (n - 5) * (n - 6)) := by
          rw [Nat.mul_assoc 4, Nat.mul_left_comm ((n - 4) * (n - 5)) 2, ← Nat.mul_assoc 4 2]
      _ = 8 * ((n - 4) * (n - 5) * (n - 6)) := rfl
  rw [hp3]
  omega

/-- Helper: for `n ≥ 12`, `n ^ 4 ≤ 192 * choose4 n`. -/
private theorem pow4_le_192_choose4 (n : Nat) (hn : 12 ≤ n) : n ^ 4 ≤ 192 * choose4 n := by
  have h24 : 24 * choose4 n = n * (n - 1) * (n - 2) * (n - 3) := by
    rw [← countInc4_eq_choose4, mul24_countInc4 n]
  have h1 : n ≤ 2 * (n - 1) := by omega
  have h2 : n ≤ 2 * (n - 2) := by omega
  have h3 : n ≤ 2 * (n - 3) := by omega
  have hmul : n * n * n * n ≤ n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl n) h1) h2) h3
  have hp4 : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h8 : n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) = 8 * (n * (n - 1) * (n - 2) * (n - 3)) := by
    calc n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3))
        = (2 * (n * (n - 1))) * (2 * (n - 2)) * (2 * (n - 3)) := by rw [Nat.mul_left_comm n 2]
      _ = (4 * (n * (n - 1) * (n - 2))) * (2 * (n - 3)) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm (n * (n - 1)) 2, ← Nat.mul_assoc 2 2, Nat.mul_assoc 4]
      _ = 8 * (n * (n - 1) * (n - 2) * (n - 3)) := by
          rw [Nat.mul_assoc 4, Nat.mul_left_comm (n * (n - 1) * (n - 2)) 2, ← Nat.mul_assoc 4 2]
  rw [hp4]
  omega

/-- **Quantitative Density Upper Bound**:
    For every `n ≥ 12` and every `σ : Perm n`:
      `125000 * count2413 σ ≤ 13097 * choose4 n + 72000000000 * n ^ 3`. -/
theorem count2413_density_bound (n : Nat) (hn : 12 ≤ n) (σ : Perm n) :
    certDen * count2413 σ ≤ certNum * choose4 n + C_err_density * n ^ 3 := by
  have hf := count2413_finite_bound n (by omega) σ
  have hp3 := pow3_le_48_choose3 n hn
  have hc3_pos : 0 < choose3 (n - 4) := by
    have : 0 < n ^ 3 := by
      have hp : n ^ 3 = n * n * n := by simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hp]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hn6 : n ^ 6 = n ^ 3 * n ^ 3 := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have herr : C_err_finite * n ^ 6 ≤ C_err_density * n ^ 3 * choose3 (n - 4) := by
    rw [hn6]
    have hmul : C_err_finite * (n ^ 3 * n ^ 3) ≤ C_err_finite * (48 * choose3 (n - 4) * n ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
    have hc : C_err_finite * (48 * choose3 (n - 4) * n ^ 3) = C_err_density * n ^ 3 * choose3 (n - 4) := by
      have heq : C_err_finite * 48 = C_err_density := by decide
      calc C_err_finite * (48 * choose3 (n - 4) * n ^ 3)
          = (C_err_finite * 48) * (choose3 (n - 4) * n ^ 3) := by rw [Nat.mul_assoc 48, ← Nat.mul_assoc]
        _ = C_err_density * n ^ 3 * choose3 (n - 4) := by rw [heq, Nat.mul_comm (choose3 (n - 4)), ← Nat.mul_assoc]
    rw [hc] at hmul; exact hmul
  have htot : (certDen * count2413 σ) * choose3 (n - 4) ≤
      (certNum * choose4 n + C_err_density * n ^ 3) * choose3 (n - 4) := by
    rw [Nat.add_mul]
    exact Nat.le_trans hf (Nat.add_le_add_left herr _)
  exact Nat.le_of_mul_le_mul_right htot hc3_pos

/-- **Landmark World-Record Theorem (Strictly Beating Sliacan–Stromquist 2018 `0.10478046`)**:
    There exists an explicit `N0` (namely `N0 = 30000000000000`) such that for EVERY `n ≥ N0`
    and EVERY permutation `σ : Perm n`:
      `100000000 * count2413 σ < 10478046 * choose4 n`. -/
theorem packing_density_2413_beats_2018_record :
    ∃ N0 : Nat, ∀ n ≥ N0, ∀ σ : Perm n,
      100000000 * count2413 σ < 10478046 * choose4 n := by
  refine ⟨30000000000000, fun n hn σ => ?_⟩
  have hd := count2413_density_bound n (by omega) σ
  have hp4 := pow4_le_192_choose4 n (by omega)
  have h800 : 100000000 * count2413 σ ≤ 10477600 * choose4 n + 57600000000000 * n ^ 3 := by
    have hmul := Nat.mul_le_mul_left 800 hd
    have h1 : 800 * (certDen * count2413 σ) = 100000000 * count2413 σ := by
      rw [← Nat.mul_assoc]; rfl
    have h2 : 800 * (certNum * choose4 n + C_err_density * n ^ 3) =
              10477600 * choose4 n + 57600000000000 * n ^ 3 := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]; rfl
    rw [h1, h2] at hmul; exact hmul
  have hn3_pos : 0 < n ^ 3 := by
    have hp : n ^ 3 = n * n * n := by simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hp]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hstrict : 192 * 57600000000000 * n ^ 3 < 446 * n ^ 4 := by
    have hp4_eq : n ^ 4 = n * n ^ 3 := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hp4_eq, ← Nat.mul_assoc 446]
    have hcoeff : 192 * 57600000000000 < 446 * n := by omega
    exact Nat.mul_lt_mul_of_pos_right hcoeff hn3_pos
  have hch : 446 * n ^ 4 ≤ 446 * (192 * choose4 n) := Nat.mul_le_mul_left 446 hp4
  have hlt_err : 57600000000000 * n ^ 3 < 446 * choose4 n := by
    have h1 : 192 * (57600000000000 * n ^ 3) < 192 * (446 * choose4 n) := by
      calc 192 * (57600000000000 * n ^ 3)
          = 192 * 57600000000000 * n ^ 3 := by rw [← Nat.mul_assoc]
        _ < 446 * n ^ 4 := hstrict
        _ ≤ 446 * (192 * choose4 n) := hch
        _ = 192 * (446 * choose4 n) := by rw [Nat.mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_left h1
  omega

/-- **Exact Asymptotic Rational Upper Bound (`p(2413) ≤ 13097 / 125000 = 0.104776`)**:
    For every positive rational `epsNum / epsDen > 0`, there exists `N0` such that for
    every `n ≥ N0` and every `σ : Perm n`:
      `125000 * epsDen * count2413 σ ≤ (13097 * epsDen + 125000 * epsNum) * choose4 n`. -/
theorem packing_density_2413_exact_rational_bound (epsNum epsDen : Nat)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) :
    ∃ N0 : Nat, ∀ n ≥ N0, ∀ σ : Perm n,
      certDen * epsDen * count2413 σ ≤
        (certNum * epsDen + certDen * epsNum) * choose4 n := by
  let N0 := 12 + 192 * C_err_density * epsDen
  refine ⟨N0, fun n hn σ => ?_⟩
  have hd := count2413_density_bound n (by omega) σ
  have hp4 := pow4_le_192_choose4 n (by omega)
  have hmul : certDen * epsDen * count2413 σ ≤
      certNum * epsDen * choose4 n + C_err_density * epsDen * n ^ 3 := by
    have h := Nat.mul_le_mul_left epsDen hd
    rw [Nat.mul_add] at h
    calc certDen * epsDen * count2413 σ
        = epsDen * (certDen * count2413 σ) := by rw [Nat.mul_comm certDen epsDen, Nat.mul_assoc]
      _ ≤ epsDen * (certNum * choose4 n) + epsDen * (C_err_density * n ^ 3) := h
      _ = certNum * epsDen * choose4 n + C_err_density * epsDen * n ^ 3 := by
          rw [Nat.mul_left_comm epsDen certNum, ← Nat.mul_assoc certNum,
              Nat.mul_left_comm epsDen C_err_density, ← Nat.mul_assoc C_err_density]
  have herr : C_err_density * epsDen * n ^ 3 ≤ certDen * epsNum * choose4 n := by
    have h1 : 192 * (C_err_density * epsDen * n ^ 3) ≤ 192 * (certDen * epsNum * choose4 n) := by
      have hcoeff : 192 * C_err_density * epsDen ≤ n := by omega
      have hle_n4 : 192 * (C_err_density * epsDen * n ^ 3) ≤ n ^ 4 := by
        have hp4_eq : n ^ 4 = n * n ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [hp4_eq]
        calc 192 * (C_err_density * epsDen * n ^ 3)
            = (192 * C_err_density * epsDen) * n ^ 3 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hcoeff
      have h1le : 1 ≤ certDen * epsNum := by unfold certDen; exact Nat.mul_pos (by decide) hnum
      calc 192 * (C_err_density * epsDen * n ^ 3)
          ≤ n ^ 4 := hle_n4
        _ ≤ 192 * choose4 n := hp4
        _ = 1 * (192 * choose4 n) := by rw [Nat.one_mul]
        _ ≤ (certDen * epsNum) * (192 * choose4 n) := Nat.mul_le_mul_right _ h1le
        _ = 192 * (certDen * epsNum * choose4 n) := by rw [Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left h1 (by decide)
  rw [Nat.add_mul]
  exact Nat.le_trans hmul (Nat.add_le_add_left herr _)

end Perm2413Record
