/-!
# Core Definitions for Finite Permutation Packing of `2413`

100% pure Lean 4.36.0 core (zero Mathlib):
- `Perm n`: bijections (finite injections) `Fin n → Fin n`, with computable inverse `invPerm`
  and 90-degree rotation `rot90` generating the $C_4 = \mathrm{Stab}_{D_4}(2413)$ action.
- `sumNat` / `sumInt`: elementary recursive sums over `Fin n` with full algebra & bijection laws.
- `is2413`, `count2413`, `deg2413`, `choose3`, `choose4`, `choose7`, and `exists_max_perm`.
- `P7` (7-point tuple) and comparison-only Lehmer encoders (`lehmer3`, `lehmer4`, `lehmer5`, `lehmer7`).
-/

namespace Perm2413Record

-- ============================================================================
-- 1. Recursive Finite Sums over `Fin n` (Pure `Init`, Zero Mathlib)
-- ============================================================================

def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_add {n : Nat} (f g : Fin n → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumInt_add {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumInt_sub {n : Nat} (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumInt_neg {n : Nat} (f : Fin n → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem sumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem sumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumInt n f := by
  have := sumInt_le (f := fun _ => (0 : Int)) (g := f) h
  rw [sumInt_zero] at this
  exact this

theorem sumInt_abs_le {n : Nat} {f : Fin n → Int} {B : Int}
    (h : ∀ i, -B ≤ f i ∧ f i ≤ B) :
    -((n : Int) * B) ≤ sumInt n f ∧ sumInt n f ≤ (n : Int) * B := by
  constructor
  · have hlo := sumInt_le (f := fun _ => -B) (g := f) (fun i => (h i).1)
    rw [sumInt_const] at hlo
    have hneg : (n : Int) * (-B) = -((n : Int) * B) := Int.mul_neg (n : Int) B
    rw [hneg] at hlo
    exact hlo
  · have hhi := sumInt_le (f := f) (g := fun _ => B) (fun i => (h i).2)
    rw [sumInt_const] at hhi
    exact hhi

theorem sumInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, sumNat]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem sumNat_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumNat]
    rw [sumNat_zero]
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i j => f i.castSucc j), ← sumNat_add]

theorem sumInt_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumInt n (fun i => sumInt m (fun j => f i j)) =
    sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumInt]
    rw [sumInt_zero]
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i j => f i.castSucc j), ← sumInt_add]

theorem sumInt_single {n : Nat} (k : Fin n) (c : Int) :
    sumInt n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumInt]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have h0 : sumInt n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0)]
        · exact sumInt_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [Fin.castSucc] at hv
            omega
          simp [hne]
      rw [h0]; simp
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hmatch : ∀ i : Fin n, (i.castSucc = k) ↔ (i = k') := by
        intro i; constructor
        · intro h; exact Fin.ext (congrArg Fin.val h)
        · intro h; exact Fin.ext (congrArg Fin.val h)
      have h1 : sumInt n (fun i : Fin n => if i.castSucc = k then c else 0) =
                sumInt n (fun i : Fin n => if i = k' then c else 0) := by
        apply sumInt_congr; intro i
        by_cases hi : i = k'
        · have hi' : i.castSucc = k := (hmatch i).mpr hi
          simp [hi, hi']
        · have hi' : i.castSucc ≠ k := fun h => hi ((hmatch i).mp h)
          simp [hi, hi']
      rw [h1, ih k']; simp [hne]

theorem sumNat_single {n : Nat} (k : Fin n) (c : Nat) :
    sumNat n (fun i => if i = k then c else 0) = c := by
  have h := sumInt_single k (c : Int)
  have h2 : sumInt n (fun i => ((if i = k then c else 0 : Nat) : Int)) = (c : Int) := by
    rw [← h]; apply sumInt_congr; intro i; split <;> rfl
  rw [sumInt_ofNat] at h2
  omega

/-- General bijection invariance of `sumInt` over `Fin n`. -/
theorem sumInt_bij {n : Nat} (e eInv : Fin n → Fin n)
    (h1 : ∀ i, eInv (e i) = i) (h2 : ∀ j, e (eInv j) = j)
    (f : Fin n → Int) :
    sumInt n (fun i => f (e i)) = sumInt n f := by
  -- Express `f (e i) = ∑ j, if j = e i then f j else 0`, swap sums, and use `j = e i ↔ i = eInv j`!
  have hexp : ∀ i : Fin n, f (e i) = sumInt n (fun j => if j = e i then f j else 0) := by
    intro i
    have hs := sumInt_single (e i) (f (e i))
    rw [← hs]
    apply sumInt_congr; intro j
    by_cases hj : j = e i
    · subst hj; simp
    · simp [hj]
  rw [sumInt_congr hexp, sumInt_swap]
  apply sumInt_congr; intro j
  have hiff : ∀ i : Fin n, (j = e i) ↔ (i = eInv j) := by
    intro i; constructor
    · intro h; rw [h, h1]
    · intro h; rw [h, h2]
  have hrew : sumInt n (fun i => if j = e i then f j else 0) =
              sumInt n (fun i => if i = eInv j then f j else 0) := by
    apply sumInt_congr; intro i
    by_cases hi : i = eInv j
    · have hj' : j = e i := (hiff i).mpr hi
      simp [hi, hj']
    · have hj' : j ≠ e i := fun h => hi ((hiff i).mp h)
      simp [hi, hj']
  rw [hrew, sumInt_single]

theorem sumNat_bij {n : Nat} (e eInv : Fin n → Fin n)
    (h1 : ∀ i, eInv (e i) = i) (h2 : ∀ j, e (eInv j) = j)
    (f : Fin n → Nat) :
    sumNat n (fun i => f (e i)) = sumNat n f := by
  have h := sumInt_bij e eInv h1 h2 (fun i => (f i : Int))
  rw [sumInt_ofNat (fun i => f (e i)), sumInt_ofNat f] at h
  omega

-- ============================================================================
-- 2. Permutations `Perm n`, Computable Inverse, and C_4 Rotation Action
-- ============================================================================

/-- A permutation of `{0, ..., n-1}`, represented as an injective map `Fin n → Fin n`. -/
structure Perm (n : Nat) where
  val : Fin n → Fin n
  inj : ∀ i j, val i = val j → i = j

def idPerm (n : Nat) : Perm n where
  val := id
  inj := fun _ _ h => h

/-- Remove a value `y` from `Fin (n+1)`, mapping any `x ≠ y` into `Fin n`. -/
private def dropVal {n : Nat} (y x : Fin (n + 1)) (h : x ≠ y) : Fin n :=
  if hlt : x.val < y.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ y.val := fun hv => h (Fin.ext hv)
      omega⟩

private theorem dropVal_inj {n : Nat} (y x1 x2 : Fin (n + 1)) (h1 : x1 ≠ y) (h2 : x2 ≠ y)
    (heq : dropVal y x1 h1 = dropVal y x2 h2) : x1 = x2 := by
  unfold dropVal at heq
  have hne1 : x1.val ≠ y.val := fun hv => h1 (Fin.ext hv)
  have hne2 : x2.val ≠ y.val := fun hv => h2 (Fin.ext hv)
  split at heq <;> split at heq
  · exact Fin.ext (congrArg Fin.val heq)
  · have hv := congrArg Fin.val heq; dsimp at hv; omega
  · have hv := congrArg Fin.val heq; dsimp at hv; omega
  · have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)

/-- Pigeonhole principle: no injection `Fin (n+1) → Fin n`. -/
private theorem no_inj_succ : ∀ n : Nat, ∀ f : Fin (n + 1) → Fin n,
    (∀ i j, f i = f j → i = j) → False
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.lt_succ_self 0⟩)
  | n + 1, f, hinj => by
    let y := f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    have hne : ∀ i : Fin (n + 1), f i.castSucc ≠ y := by
      intro i heq
      have h := hinj i.castSucc ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ heq
      have hv := congrArg Fin.val h
      dsimp [Fin.castSucc] at hv
      omega
    let g : Fin (n + 1) → Fin n := fun i => dropVal y (f i.castSucc) (hne i)
    have hginj : ∀ i j, g i = g j → i = j := by
      intro i j heq
      have hf := dropVal_inj y (f i.castSucc) (f j.castSucc) (hne i) (hne j) heq
      have hcs := hinj i.castSucc j.castSucc hf
      exact Fin.ext (congrArg Fin.val hcs)
    exact no_inj_succ n g hginj

/-- Every injection `Fin n → Fin n` is surjective! -/
theorem Perm.surj {n : Nat} (σ : Perm n) (y : Fin n) : ∃ x : Fin n, σ.val x = y := by
  cases n with
  | zero => exact Fin.elim0 y
  | succ m =>
    -- Scan `0..m` computably via `findPreimageAux`
    have hscan : ∀ k : Nat, k ≤ m + 1 →
        (∃ i : Fin (m + 1), i.val < k ∧ σ.val i = y) ∨
        (∀ i : Fin (m + 1), i.val < k → σ.val i ≠ y) := by
      intro k
      induction k with
      | zero =>
        intro _; right; intro i hi; omega
      | succ k ih =>
        intro hk
        cases ih (by omega) with
        | inl hex =>
          left
          let ⟨i, hi, hval⟩ := hex
          exact ⟨i, by omega, hval⟩
        | inr hall =>
          by_cases hnow : σ.val ⟨k, by omega⟩ = y
          · left; exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hnow⟩
          · right
            intro i hi
            by_cases hik : i.val = k
            · have : i = ⟨k, by omega⟩ := Fin.ext hik
              rw [this]; exact hnow
            · exact hall i (by omega)
    cases hscan (m + 1) (Nat.le_refl _) with
    | inl hex =>
      let ⟨i, _, hval⟩ := hex
      exact ⟨i, hval⟩
    | inr hnone =>
      have hall : ∀ i : Fin (m + 1), σ.val i ≠ y := fun i => hnone i i.isLt
      let g : Fin (m + 1) → Fin m := fun i => dropVal y (σ.val i) (hall i)
      have hginj : ∀ i j, g i = g j → i = j := fun i j heq =>
        σ.inj i j (dropVal_inj y (σ.val i) (σ.val j) (hall i) (hall j) heq)
      exact False.elim (no_inj_succ m g hginj)

/-- Computable preimage search for `σ : Perm n`. -/
private def findPreAux {n : Nat} (σ : Perm n) (y : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if σ.val ⟨k, by omega⟩ = y then some ⟨k, by omega⟩
    else findPreAux σ y k (by omega)

private theorem findPreAux_some {n : Nat} (σ : Perm n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin n),
      findPreAux σ y k hk = some x → σ.val x = y
  | 0, _, _, h => by simp [findPreAux] at h
  | k + 1, hk, x, h => by
    unfold findPreAux at h
    split at h
    · rename_i heq
      cases h
      exact heq
    · exact findPreAux_some σ y k (by omega) x h

private theorem findPreAux_none {n : Nat} (σ : Perm n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      findPreAux σ y k hk = none → ∀ i : Fin n, i.val < k → σ.val i ≠ y
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h, i, hi => by
    unfold findPreAux at h
    split at h
    · cases h
    · rename_i hne
      by_cases hik : i.val = k
      · have : i = ⟨k, by omega⟩ := Fin.ext hik
        rw [this]; exact hne
      · exact findPreAux_none σ y k (by omega) h i (by omega)

/-- Computable inverse permutation `invPerm σ : Perm n` (zero `Classical.choice`!). -/
def invPerm {n : Nat} (σ : Perm n) : Perm n where
  val y :=
    match h : findPreAux σ y n (Nat.le_refl n) with
    | some x => x
    | none =>
      False.elim (by
        let ⟨x, hx⟩ := σ.surj y
        exact findPreAux_none σ y n (Nat.le_refl n) h x x.isLt hx)
  inj y1 y2 heq := by
    dsimp only at heq
    cases h1 : findPreAux σ y1 n (Nat.le_refl n) with
    | none =>
      exfalso; let ⟨x, hx⟩ := σ.surj y1
      exact findPreAux_none σ y1 n (Nat.le_refl n) h1 x x.isLt hx
    | some x1 =>
      cases h2 : findPreAux σ y2 n (Nat.le_refl n) with
      | none =>
        exfalso; let ⟨x, hx⟩ := σ.surj y2
        exact findPreAux_none σ y2 n (Nat.le_refl n) h2 x x.isLt hx
      | some x2 =>
        rw [h1, h2] at heq
        have hx1 := findPreAux_some σ y1 n (Nat.le_refl n) x1 h1
        have hx2 := findPreAux_some σ y2 n (Nat.le_refl n) x2 h2
        rw [← hx1, ← hx2, heq]

theorem Perm.val_invPerm {n : Nat} (σ : Perm n) (y : Fin n) :
    σ.val ((invPerm σ).val y) = y := by
  dsimp only [invPerm]
  cases h : findPreAux σ y n (Nat.le_refl n) with
  | none =>
    exfalso; let ⟨x, hx⟩ := σ.surj y
    exact findPreAux_none σ y n (Nat.le_refl n) h x x.isLt hx
  | some x =>
    exact findPreAux_some σ y n (Nat.le_refl n) x h

theorem Perm.invPerm_val {n : Nat} (σ : Perm n) (x : Fin n) :
    (invPerm σ).val (σ.val x) = x :=
  σ.inj _ _ (σ.val_invPerm (σ.val x))

/-- Reverse index `i ↦ n - 1 - i` on `Fin n`. -/
def finRev {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

theorem finRev_invol {n : Nat} (i : Fin n) : finRev (finRev i) = i := by
  apply Fin.ext; dsimp [finRev]; omega

theorem finRev_inj {n : Nat} {i j : Fin n} (h : finRev i = finRev j) : i = j := by
  have := congrArg finRev h
  rw [finRev_invol, finRev_invol] at this
  exact this

/-- 90-degree counterclockwise rotation (`D4Elem::InvRev`: `(x, y) ↦ (n - 1 - y, x)`). -/
def rot90 {n : Nat} (σ : Perm n) : Perm n where
  val i := (invPerm σ).val (finRev i)
  inj i j h := finRev_inj ((invPerm σ).inj _ _ h)

/-- Key geometric characterization of `rot90`: `(rot90 σ).val (finRev (σ.val x)) = x`. -/
theorem rot90_spec {n : Nat} (σ : Perm n) (x : Fin n) :
    (rot90 σ).val (finRev (σ.val x)) = x := by
  dsimp [rot90]
  rw [finRev_invol, σ.invPerm_val]

theorem rot90_val_lt_iff {n : Nat} (σ : Perm n) (a b : Fin n) :
    ((rot90 σ).val (finRev (σ.val a))).val < ((rot90 σ).val (finRev (σ.val b))).val ↔ a.val < b.val := by
  rw [rot90_spec, rot90_spec]

/-- Iterate `rot90` `k` times (`k = 0, 1, 2, 3` gives all 4 elements of `C_4`). -/
def rotC4 {n : Nat} : Nat → Perm n → Perm n
  | 0, σ => σ
  | k + 1, σ => rot90 (rotC4 k σ)

-- ============================================================================
-- 3. Pattern `2413`, Counting, Degrees, Binomials, and Maximizer Existence
-- ============================================================================

/-- Check whether 4 distinct values `(a, b, c, d)` (at increasing x-positions) form `2413`
    (i.e. `c < a < d < b`). -/
def is2413 (a b c d : Nat) : Bool :=
  decide (c < a) && decide (a < d) && decide (d < b)

def is2413I (a b c d : Nat) : Int :=
  if is2413 a b c d then 1 else 0

/-- Exact number of `2413` copies in `σ : Perm n`. -/
def count2413 {n : Nat} (σ : Perm n) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
    if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
       is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    then 1 else 0

/-- Exact `2413`-degree of point `v : Fin n` in `σ : Perm n`. -/
def deg2413 {n : Nat} (σ : Perm n) (v : Fin n) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
    if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
       i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
       is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
    then 1 else 0

/-- Exact binomial coefficients `C(n, 3)`, `C(n, 4)`, `C(n, 7)`. -/
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
def choose4 (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) / 24
def choose7 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) / 5040

/-- Helper: `6 ∣ n * (n - 1) * (n - 2)`. -/
theorem dvd6_falling3 (n : Nat) : 6 ∣ n * (n - 1) * (n - 2) := by
  by_cases h0 : n % 6 = 0
  · exact ⟨(n / 6) * (n - 1) * (n - 2), by
      have : n = 6 * (n / 6) := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_assoc, Nat.mul_assoc]⟩
  · by_cases h1 : n % 6 = 1
    · cases n with
      | zero => omega
      | succ m =>
        have : m = 6 * (m / 6) := by omega
        exact ⟨(m + 1) * (m / 6) * (m - 1), by
          have h1' : m + 1 - 1 = m := by omega
          have h2' : m + 1 - 2 = m - 1 := by omega
          rw [h1', h2']
          conv => lhs; rw [this]
          rw [Nat.mul_left_comm (m + 1) 6 (m / 6), Nat.mul_assoc]⟩
    · by_cases h2 : n % 6 = 2
      · have h2' : n - 2 = 6 * ((n - 2) / 6) := by omega
        exact ⟨n * (n - 1) * ((n - 2) / 6), by
          conv => lhs; rw [h2']
          rw [Nat.mul_left_comm (n * (n - 1)) 6 ((n - 2) / 6)]⟩
      · by_cases h3 : n % 6 = 3
        · have ha : n = 3 * (n / 3) := by omega
          have hb : n - 1 = 2 * ((n - 1) / 2) := by omega
          exact ⟨(n / 3) * ((n - 1) / 2) * (n - 2), by
            conv => lhs; rw [ha, hb]
            calc 3 * (n / 3) * (2 * ((n - 1) / 2)) * (n - 2)
                = (3 * 2) * ((n / 3) * ((n - 1) / 2)) * (n - 2) := by
                  rw [Nat.mul_assoc 3, Nat.mul_left_comm (n / 3) 2, ← Nat.mul_assoc 3 2, Nat.mul_assoc (3 * 2)]
              _ = 6 * ((n / 3) * ((n - 1) / 2) * (n - 2)) := by rw [Nat.mul_assoc]⟩
        · by_cases h4 : n % 6 = 4
          · have ha : n = 2 * (n / 2) := by omega
            have hb : n - 1 = 3 * ((n - 1) / 3) := by omega
            exact ⟨(n / 2) * ((n - 1) / 3) * (n - 2), by
              conv => lhs; rw [ha, hb]
              calc 2 * (n / 2) * (3 * ((n - 1) / 3)) * (n - 2)
                  = (2 * 3) * ((n / 2) * ((n - 1) / 3)) * (n - 2) := by
                    rw [Nat.mul_assoc 2, Nat.mul_left_comm (n / 2) 3, ← Nat.mul_assoc 2 3, Nat.mul_assoc (2 * 3)]
                _ = 6 * ((n / 2) * ((n - 1) / 3) * (n - 2)) := by rw [Nat.mul_assoc]⟩
          · have h5 : n % 6 = 5 := by omega
            have ha : n - 1 = 2 * ((n - 1) / 2) := by omega
            have hb : n - 2 = 3 * ((n - 2) / 3) := by omega
            exact ⟨n * ((n - 1) / 2) * ((n - 2) / 3), by
              conv => lhs; rw [ha, hb]
              calc n * (2 * ((n - 1) / 2)) * (3 * ((n - 2) / 3))
                  = (2 * 3) * (n * ((n - 1) / 2) * ((n - 2) / 3)) := by
                    rw [Nat.mul_left_comm n 2, Nat.mul_assoc 2, Nat.mul_left_comm (n * ((n - 1) / 2)) 3, ← Nat.mul_assoc 2 3]
                _ = 6 * (n * ((n - 1) / 2) * ((n - 2) / 3)) := rfl⟩

/-- `sumNat` of strictly increasing 3-tuples equals `choose3 n`. -/
def countInc3 (n : Nat) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 =>
    if i0.val < i1.val ∧ i1.val < i2.val then 1 else 0

/-- `sumNat` of strictly increasing 4-tuples equals `choose4 n`. -/
def countInc4 (n : Nat) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
    if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val then 1 else 0

/-- `sumNat` of strictly increasing 7-tuples equals `choose7 n`. -/
def countInc7 (n : Nat) : Nat :=
  sumNat n fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
  sumNat n fun i4 => sumNat n fun i5 => sumNat n fun i6 =>
    if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
       i3.val < i4.val ∧ i4.val < i5.val ∧ i5.val < i6.val
    then 1 else 0

/-- `count2413 σ` is trivially bounded above by `n ^ 4`. -/
theorem count2413_le_pow4 {n : Nat} (σ : Perm n) : count2413 σ ≤ n ^ 4 := by
  unfold count2413
  have h1 : ∀ i0 i1 i2 i3 : Fin n,
      (if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
          is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
       then 1 else 0) ≤ 1 := by
    intro _ _ _ _; split <;> omega
  calc sumNat n (fun i0 => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
          if i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
             is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
          then 1 else 0)
      ≤ sumNat n (fun _ => sumNat n fun _ => sumNat n fun _ => sumNat n fun _ => 1) :=
        sumNat_le fun i0 => sumNat_le fun i1 => sumNat_le fun i2 => sumNat_le fun i3 => h1 i0 i1 i2 i3
    _ = n ^ 4 := by
        simp only [sumNat_const, Nat.mul_one]
        have hp : n ^ 4 = n * (n * (n * n)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        omega

/-- Existence of a maximizer of any `Nat`-valued bounded predicate (pure core, 10 lines). -/
private theorem exists_max_nat_le (P : Nat → Prop) :
    ∀ B : Nat, (∃ c, c ≤ B ∧ P c) → (∀ c, P c → c ≤ B) →
      ∃ m, P m ∧ ∀ c, P c → c ≤ m
  | 0, ⟨c, hc, hPc⟩, hub => ⟨0, by have : c = 0 := by omega; rw [← this]; exact hPc, fun x hx => hub x hx⟩
  | B + 1, hex, hub => by
    by_cases htop : P (B + 1)
    · exact ⟨B + 1, htop, hub⟩
    · have hex' : ∃ c, c ≤ B ∧ P c := by
        let ⟨c, hc, hPc⟩ := hex
        have hne : c ≠ B + 1 := fun heq => htop (heq ▸ hPc)
        exact ⟨c, by omega, hPc⟩
      have hub' : ∀ c, P c → c ≤ B := fun c hPc => by
        have hle := hub c hPc
        have hne : c ≠ B + 1 := fun heq => htop (heq ▸ hPc)
        omega
      exact exists_max_nat_le P B hex' hub'

/-- For every `n : Nat`, there exists a permutation `σmax : Perm n` maximizing `count2413`. -/
theorem exists_max_perm (n : Nat) :
    ∃ σmax : Perm n, ∀ σ : Perm n, count2413 σ ≤ count2413 σmax := by
  let P : Nat → Prop := fun c => ∃ σ : Perm n, count2413 σ = c
  have hex : ∃ c, c ≤ n ^ 4 ∧ P c := ⟨count2413 (idPerm n), count2413_le_pow4 (idPerm n), idPerm n, rfl⟩
  have hub : ∀ c, P c → c ≤ n ^ 4 := fun c ⟨σ, hσ⟩ => hσ ▸ count2413_le_pow4 σ
  let ⟨m, ⟨σmax, hm⟩, hmax⟩ := exists_max_nat_le P (n ^ 4) hex hub
  exact ⟨σmax, fun σ => by rw [hm]; exact hmax (count2413 σ) ⟨σ, rfl⟩⟩

/-- `∑_v deg2413 σ v = 4 * count2413 σ`. -/
theorem sum_deg2413 {n : Nat} (σ : Perm n) :
    sumNat n (fun v => deg2413 σ v) = 4 * count2413 σ := by
  unfold deg2413 count2413
  rw [sumNat_swap]
  have step1 : ∀ i0 : Fin n,
      sumNat n (fun v => sumNat n fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
           i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
           is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
        then 1 else 0) =
      sumNat n (fun i1 => sumNat n fun i2 => sumNat n fun i3 =>
        sumNat n (fun v =>
          if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
             i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
             is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
          then 1 else 0)) := by
    intro i0
    rw [sumNat_swap]
    apply sumNat_congr; intro i1
    rw [sumNat_swap]
    apply sumNat_congr; intro i2
    rw [sumNat_swap]
  rw [sumNat_congr step1, ← sumNat_mul_left]
  apply sumNat_congr; intro i0
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro i1
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro i2
  rw [← sumNat_mul_left]
  apply sumNat_congr; intro i3
  by_cases hcond : i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
                   is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
  · let ⟨hlt01, hlt12, hlt23, h24⟩ := hcond
    have h4 : ∀ v : Fin n,
        (if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
            i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
         then 1 else 0) =
        (if v = i0 then 1 else 0) + (if v = i1 then 1 else 0) +
        (if v = i2 then 1 else 0) + (if v = i3 then 1 else 0) := by
      intro v
      have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; omega
      have hne02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have hne03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
      have hne13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      have hne23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; omega
      by_cases h0 : v = i0
      · subst h0; simp [hlt01, hlt12, hlt23, h24, hne01, hne02, hne03]
      · by_cases h1 : v = i1
        · subst h1; simp [hlt01, hlt12, hlt23, h24, hne01, hne12, hne13, Ne.symm hne01]
        · by_cases h2 : v = i2
          · subst h2; simp [hlt01, hlt12, hlt23, h24, hne02, hne12, hne23, Ne.symm hne02, Ne.symm hne12]
          · by_cases h3 : v = i3
            · subst h3; simp [hlt01, hlt12, hlt23, h24, hne03, hne13, hne23, Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]
            · simp [h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    rw [sumNat_congr h4, sumNat_add, sumNat_add, sumNat_add,
        sumNat_single, sumNat_single, sumNat_single, sumNat_single]
    simp [hlt01, hlt12, hlt23, h24]
  · have hz : ∀ v : Fin n,
        (if (i0 = v ∨ i1 = v ∨ i2 = v ∨ i3 = v) ∧
            i0.val < i1.val ∧ i1.val < i2.val ∧ i2.val < i3.val ∧
            is2413 (σ.val i0).val (σ.val i1).val (σ.val i2).val (σ.val i3).val = true
         then 1 else 0) = 0 := by
      intro v
      rw [if_neg]
      intro hc
      exact hcond hc.2
    rw [sumNat_congr hz, sumNat_zero, if_neg hcond]
    rfl

-- ============================================================================
-- 4. Compact 7-Point Representation `P7` & Comparison-Only Lehmer Encoders
-- ============================================================================

/-- Fast flat 7-tuple of `Nat`s representing either a standardized 7-permutation or
    raw y-values `(σ(i0), ..., σ(i6))` of a 7-subset. -/
structure P7 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  deriving Repr, DecidableEq

def P7.get (p : P7) : Nat → Nat
  | 0 => p.v0
  | 1 => p.v1
  | 2 => p.v2
  | 3 => p.v3
  | 4 => p.v4
  | 5 => p.v5
  | _ => p.v6

@[inline] def lt1 (x y : Nat) : Nat := if y < x then 1 else 0

/-- Comparison-only Lehmer codes (depend strictly on pairwise `<`, no standardization needed!). -/
def lehmer3 (a b c : Nat) : Nat :=
  (lt1 a b + lt1 a c) * 2 + lt1 b c

def lehmer4 (a b c d : Nat) : Nat :=
  (lt1 a b + lt1 a c + lt1 a d) * 6 +
  (lt1 b c + lt1 b d) * 2 +
  lt1 c d

def lehmer5 (a b c d e : Nat) : Nat :=
  (lt1 a b + lt1 a c + lt1 a d + lt1 a e) * 24 +
  (lt1 b c + lt1 b d + lt1 b e) * 6 +
  (lt1 c d + lt1 c e) * 2 +
  lt1 d e

def lehmer7 (p : P7) : Nat :=
  (lt1 p.v0 p.v1 + lt1 p.v0 p.v2 + lt1 p.v0 p.v3 + lt1 p.v0 p.v4 + lt1 p.v0 p.v5 + lt1 p.v0 p.v6) * 720 +
  (lt1 p.v1 p.v2 + lt1 p.v1 p.v3 + lt1 p.v1 p.v4 + lt1 p.v1 p.v5 + lt1 p.v1 p.v6) * 120 +
  (lt1 p.v2 p.v3 + lt1 p.v2 p.v4 + lt1 p.v2 p.v5 + lt1 p.v2 p.v6) * 24 +
  (lt1 p.v3 p.v4 + lt1 p.v3 p.v5 + lt1 p.v3 p.v6) * 6 +
  (lt1 p.v4 p.v5 + lt1 p.v4 p.v6) * 2 +
  lt1 p.v5 p.v6

/-- Rank-standardize any `P7` with 7 distinct values into a canonical `0..6` `P7`. -/
def rankInP7 (p : P7) (x : Nat) : Nat :=
  lt1 x p.v0 + lt1 x p.v1 + lt1 x p.v2 + lt1 x p.v3 + lt1 x p.v4 + lt1 x p.v5 + lt1 x p.v6

def standardizeP7 (p : P7) : P7 :=
  ⟨rankInP7 p p.v0, rankInP7 p p.v1, rankInP7 p p.v2, rankInP7 p p.v3,
   rankInP7 p p.v4, rankInP7 p p.v5, rankInP7 p p.v6⟩

/-- Find index `0..6` where `p` equals `target` (for standardized `0..6` `P7`). -/
def findIdxP7 (p : P7) (t : Nat) : Nat :=
  if p.v0 == t then 0 else
  if p.v1 == t then 1 else
  if p.v2 == t then 2 else
  if p.v3 == t then 3 else
  if p.v4 == t then 4 else
  if p.v5 == t then 5 else 6

/-- 90-degree rotation (`D4Elem::InvRev`: `(x, y) ↦ (6 - y, x)`) on a standardized `0..6` `P7`. -/
def rot90P7 (p : P7) : P7 :=
  ⟨findIdxP7 p 6, findIdxP7 p 5, findIdxP7 p 4, findIdxP7 p 3,
   findIdxP7 p 2, findIdxP7 p 1, findIdxP7 p 0⟩

def rotC4P7 : Nat → P7 → P7
  | 0, p => p
  | k + 1, p => rot90P7 (rotC4P7 k p)

/-- Extract `P7` from a `Perm 7`. -/
def permToP7 (H : Perm 7) : P7 :=
  ⟨(H.val 0).val, (H.val 1).val, (H.val 2).val, (H.val 3).val,
   (H.val 4).val, (H.val 5).val, (H.val 6).val⟩

/-- Extract raw `P7` of `σ : Perm n` on 7 indices. -/
def subRawP7 {n : Nat} (σ : Perm n) (i0 i1 i2 i3 i4 i5 i6 : Fin n) : P7 :=
  ⟨(σ.val i0).val, (σ.val i1).val, (σ.val i2).val, (σ.val i3).val,
   (σ.val i4).val, (σ.val i5).val, (σ.val i6).val⟩

end Perm2413Record
