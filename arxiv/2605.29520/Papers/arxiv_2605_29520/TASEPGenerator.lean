module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# Open-TASEP Kronecker Generators, Algebraic Relations, and Digraph Dynamics
Markov generator, Kronecker structure, local generator algebra, digraph Laplacian, walk counts,
and matrix-exponential transition semigroup for the open-boundary TASEP on `N` sites.
## Main declarations
- `Papers.arxiv_2605_29520.Config`, `idxEquiv`, `kroneckerFin`, `kroneckerPow`, `kroneckerChain`.
- `Papers.arxiv_2605_29520.localLeftGen`, `localRightGen`, `localHopGen`, `IsTASEPStep`.
- `Papers.arxiv_2605_29520.siteGen`, `tasepGen`, `homSiteGen`, `homTasepGen`, `homSiteGenDiag`.
- `Papers.arxiv_2605_29520.siteGen_mul_succ_mul_self_eq_zero`, `siteGen_pow`, `homSiteGen_sq`.
- `Papers.arxiv_2605_29520.tasepDigraph`, `transitionRateMatrix`, `walkCount`,
  `transitionProbMatrix`.
## Source correspondence
- `main.tex` (`arXiv:2605.29520v1`, Secs. 2.1 & 3.2, ll. 70--149,
  758--778, 810--822).
## Formalization Notes
- Line 116: `h_i^m = (-1)^{m-1} \theta_i^{m-1} h_i` requires `1 ≤ m`.
- Line 772: `h_1^{(2)}` is `E_{21} ⊗ I^{⊗(N-1)}` (matching `a = E_{21} - E_{11}`), not `E_{12}`.
- Lines 813--821: `d_r = E_{y_r + 1, x_r + 1}` (`E_{21}` on `0 → 1`).
-/
public section
open Finset Function
namespace Papers.arxiv_2605_29520
/-! ### 1. State space and big-endian index bijection -/
/-- Binary particle configuration on an open lattice segment of `N` sites (`0` empty, `1` full). -/
abbrev Config (N : ℕ) : Type := Fin N → Fin 2
/-- Zero-based big-endian binary value `\sum_{k=0}^{N-1} x_k 2^{N - 1 - k}` of `x : Config N`. -/
def idxVal {N : ℕ} (x : Config N) : ℕ := ∑ k : Fin N, (x k).val * 2 ^ (N - 1 - k.val)
lemma idxVal_def {N : ℕ} (x : Config N) :
    idxVal x = ∑ k : Fin N, (x k).val * 2 ^ (N - 1 - k.val) := by rfl
private lemma idxVal_succ {N : ℕ} (x : Config (N + 1)) :
    idxVal x = (x 0).val * 2 ^ N + idxVal (Fin.tail x) := by
  rw [idxVal, Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    Fin.val_succ]; exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [Fin.tail_def]; congr 2; omega)
private lemma idxVal_add {m n : ℕ} (x : Config (m + n)) :
    idxVal x = idxVal (x ∘ Fin.castAdd n) * 2 ^ n + idxVal (x ∘ Fin.natAdd m) := by
  rw [idxVal, Fin.sum_univ_add, idxVal, sum_mul, idxVal]; congr 1 <;> refine sum_congr rfl fun i _ ↦
    ?_ <;> [simp only [comp_apply, Fin.val_castAdd, mul_assoc, ← pow_add];
      simp only [comp_apply, Fin.val_natAdd]] <;> (congr 2; omega)
/-- Big-endian lexicographic equivalence between `Config N` and `Fin (2 ^ N)`. -/
def idxEquiv : (N : ℕ) → Config N ≃ Fin (2 ^ N)
  | 0 => ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ Fin.elim0, fun _ ↦ Subsingleton.elim _ _,
      fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt).symm⟩
  | N + 1 => ((Fin.consEquiv fun _ ↦ Fin 2).symm.trans (Equiv.prodCongr (.refl _)
      (idxEquiv N))).trans (finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ N = 2 ^ (N + 1))))
/-- The underlying natural value of `idxEquiv N x` is `idxVal x`. -/
@[simp] theorem idxEquiv_apply_val {N : ℕ} (x : Config N) : (idxEquiv N x).val = idxVal x := by
  induction N with | zero => exact Nat.lt_one_iff.mp (idxEquiv 0 x).isLt | succ N ih =>
    change (finProdFinEquiv (x 0, idxEquiv N (Fin.tail x))).val = idxVal x
    rw [finProdFinEquiv_apply_val, ih (Fin.tail x), idxVal_succ]; ring
/-- Every configuration `x : Config N` has zero-based index strictly below `2 ^ N`. -/
theorem idxVal_lt {N : ℕ} (x : Config N) : idxVal x < 2 ^ N :=
  idxEquiv_apply_val x ▸ (idxEquiv N x).isLt
lemma idxEquiv_def {N : ℕ} (x : Config N) : idxEquiv N x = ⟨idxVal x, idxVal_lt x⟩ :=
  Fin.ext (idxEquiv_apply_val x)
/-- Two `2^N × 2^N` real matrices are equal when they agree on all configuration pairs. -/
theorem matrix_ext_idxEquiv {N : ℕ} {M₁ M₂ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ}
    (h : ∀ y x : Config N, M₁ (idxEquiv N y) (idxEquiv N x) = M₂ (idxEquiv N y) (idxEquiv N x)) :
    M₁ = M₂ := by ext i j; simpa using h ((idxEquiv N).symm i) ((idxEquiv N).symm j)
/-- One-based index `1 + \sum_{k=1}^N x_k 2^{N - k} \in \{1, \dots, 2^N\}` of a configuration. -/
def idxOneBased {N : ℕ} (x : Config N) : ℕ := idxVal x + 1
lemma idxOneBased_def {N : ℕ} (x : Config N) : idxOneBased x = idxVal x + 1 := by rfl
/-! ### 2. Kronecker products on `Fin`-indexed real matrices and local generators -/
/-- Big-endian Kronecker product `A ⊗ B` reindexed along `finProdFinEquiv`. -/
noncomputable def kroneckerFin {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)
lemma kroneckerFin_def {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerFin A B =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B) := by rfl
/-- Entry of `kroneckerFin A B` at big-endian product indices. -/
@[simp] theorem kroneckerFin_finProdFinEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i₁ j₁ : Fin m) (i₂ j₂ : Fin n) :
    kroneckerFin A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ := by
  simp [kroneckerFin]
/-- Mixed-product property `(A₁ ⊗ B₁)(A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)` for `kroneckerFin`. -/
theorem kroneckerFin_mul_kroneckerFin {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerFin A₁ B₁ * kroneckerFin A₂ B₂ = kroneckerFin (A₁ * A₂) (B₁ * B₂) := by
  simp only [kroneckerFin, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
/-- Iterated Kronecker power `A^{\otimes m}` of a `2 × 2` real matrix on `Fin (2 ^ m)`. -/
noncomputable def kroneckerPow (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => 1
  | m + 1 => Matrix.reindex (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1)))
      (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1))) (kroneckerFin A (kroneckerPow A m))
private lemma kroneckerPow_succ (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : kroneckerPow A (m + 1) =
    Matrix.reindex (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1)))
      (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1))) (kroneckerFin A (kroneckerPow A m)) := rfl
/-- Every Kronecker power of the `2 × 2` identity matrix is the identity matrix. -/
@[simp] theorem kroneckerPow_one (m : ℕ) : kroneckerPow 1 m = 1 := by
  induction m with | zero => rfl | succ m ih => simp [kroneckerPow_succ, ih, kroneckerFin]
/-- Ordered Kronecker product `\bigotimes_{r=0}^{N-1} d_r` of `N` local `2 × 2` real matrices. -/
noncomputable def kroneckerChain {N : ℕ} (d : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := match N with
  | 0 => 1
  | N + 1 => Matrix.reindex (finCongr (by ring : 2 * 2 ^ N = 2 ^ (N + 1)))
      (finCongr (by ring : 2 * 2 ^ N = 2 ^ (N + 1)))
      (kroneckerFin (d 0) (kroneckerChain (Fin.tail d)))
private lemma kroneckerChain_zero (d : Fin 0 → _) : kroneckerChain d = 1 := rfl
private lemma kroneckerChain_succ {N : ℕ} (d : Fin (N + 1) → Matrix (Fin 2) (Fin 2) ℝ) :
    kroneckerChain d = Matrix.reindex (finCongr (by ring : 2 * 2 ^ N = 2 ^ (N + 1)))
      (finCongr (by ring : 2 * 2 ^ N = 2 ^ (N + 1)))
      (kroneckerFin (d 0) (kroneckerChain (Fin.tail d))) := rfl
/-- Entry of `kroneckerChain d` at `(idxEquiv N y, idxEquiv N x)` factors over sites. -/
@[simp] theorem kroneckerChain_idxEquiv {N : ℕ} (d : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (y x : Config N) :
    kroneckerChain d (idxEquiv N y) (idxEquiv N x) = ∏ r : Fin N, d r (y r) (x r) := by
  induction N with
  | zero => rw [kroneckerChain_zero, show idxEquiv 0 y = idxEquiv 0 x from Fin.ext (by omega)]; simp
  | succ N ih =>
    change kroneckerFin (d 0) (kroneckerChain (Fin.tail d))
      (finProdFinEquiv (y 0, idxEquiv N (Fin.tail y)))
      (finProdFinEquiv (x 0, idxEquiv N (Fin.tail x))) = _
    rw [kroneckerFin_finProdFinEquiv, ih (Fin.tail d) (Fin.tail y) (Fin.tail x), Fin.prod_univ_succ]
    rfl
/-- Sitewise mixed-product property `(\bigotimes_r d_1(r))(\bigotimes_r d_2(r))` for chains. -/
theorem kroneckerChain_mul {N : ℕ} (d₁ d₂ : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    kroneckerChain d₁ * kroneckerChain d₂ = kroneckerChain fun r ↦ d₁ r * d₂ r := by
  induction N with | zero => simp [kroneckerChain_zero] | succ N ih =>
    simp only [kroneckerChain_succ, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, kroneckerFin_mul_kroneckerFin, ih]; rfl
private lemma kroneckerChain_eq_zero {N : ℕ} {d : Fin N → Matrix (Fin 2) (Fin 2) ℝ} (r : Fin N)
    (hr : d r = 0) : kroneckerChain d = 0 := by
  apply matrix_ext_idxEquiv; intro y x; rw [kroneckerChain_idxEquiv]
  exact prod_eq_zero (mem_univ r) (by simp [hr])
private lemma kroneckerPow_eq_kroneckerChain (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) :
    kroneckerPow A m = kroneckerChain (fun _ : Fin m ↦ A) := by
  induction m with | zero => rfl | succ m ih =>
    simp [kroneckerPow_succ, kroneckerChain_succ, Fin.tail_def, ih]
/-- Basis unit `E_{\mathrm{idx}(y), \mathrm{idx}(x)}` factors as a chain of `2 × 2` units. -/
theorem single_idxEquiv_eq_kroneckerChain {N : ℕ} (y x : Config N) :
    Matrix.single (idxEquiv N y) (idxEquiv N x) (1 : ℝ) =
      kroneckerChain (fun r ↦ Matrix.single (y r) (x r) 1) := by
  apply matrix_ext_idxEquiv; intro y' x'; rw [kroneckerChain_idxEquiv]
  have hf (r : Fin N) : Matrix.single (y r) (x r) (1 : ℝ) (y' r) (x' r) =
      if y r = y' r ∧ x r = x' r then 1 else 0 := by simp [Matrix.single_apply]
  simp_rw [hf, prod_boole]; simp [Matrix.single_apply, (idxEquiv N).injective.eq_iff,
    funext_iff, forall_and]
/-- Left-boundary local generator `a = E_{21} - E_{11}`. -/
noncomputable def localLeftGen : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single 1 0 1 - Matrix.single 0 0 1
lemma localLeftGen_def : localLeftGen = Matrix.single 1 0 1 - Matrix.single 0 0 1 := by rfl
/-- Explicit `2 × 2` entries of `localLeftGen`. -/
theorem localLeftGen_apply (i j : Fin 2) :
    localLeftGen i j = if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [localLeftGen]
/-- Right-boundary local generator `b = E_{12} - E_{22}`. -/
noncomputable def localRightGen : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.single 0 1 1 - Matrix.single 1 1 1
lemma localRightGen_def : localRightGen = Matrix.single 0 1 1 - Matrix.single 1 1 1 := by rfl
/-- Explicit `2 × 2` entries of `localRightGen`. -/
theorem localRightGen_apply (i j : Fin 2) :
    localRightGen i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [localRightGen]
/-- Bulk nearest-neighbor hopping generator `c = E_{12} ⊗ E_{21} - E_{22} ⊗ E_{11}` on `Fin 4`. -/
noncomputable def localHopGen : Matrix (Fin 4) (Fin 4) ℝ :=
  kroneckerFin (Matrix.single (0 : Fin 2) 1 1) (Matrix.single (1 : Fin 2) 0 1) -
    kroneckerFin (Matrix.single (1 : Fin 2) 1 1) (Matrix.single (0 : Fin 2) 0 1)
lemma localHopGen_def : localHopGen =
    kroneckerFin (Matrix.single (0 : Fin 2) 1 1) (Matrix.single (1 : Fin 2) 0 1) -
      kroneckerFin (Matrix.single (1 : Fin 2) 1 1) (Matrix.single (0 : Fin 2) 0 1) := by rfl
private lemma localHopGen_eq_single_sub_single :
    localHopGen = Matrix.single 1 2 1 - Matrix.single 2 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [localHopGen, kroneckerFin, finProdFinEquiv, Matrix.single, Fin.modNat, Fin.divNat]
/-- Explicit `4 × 4` entries of `localHopGen`: `(1, 2) ↦ 1`, `(2, 2) ↦ -1`, and `0` elsewhere. -/
theorem localHopGen_apply (i j : Fin 4) :
    localHopGen i j = if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 2 then -1 else 0 := by
  rw [localHopGen_eq_single_sub_single]; fin_cases i <;> fin_cases j <;> simp
/-! ### 3. Single-step transitions, sitewise generators, and diagonal/off-diagonal split -/
/-- Single-step open-TASEP transition `x → y` at bond/boundary `k : Fin (N + 1)` (`0 < N`). -/
def IsTASEPStep {N : ℕ} (k : Fin (N + 1)) (x y : Config N) : Prop := ∃ hN : 0 < N,
  if k.val = 0 then x ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 ∧ ∀ r : Fin N, r.val ≠ 0 → y r = x r
  else if hkN : k.val < N then x ⟨k.val - 1, by omega⟩ = 1 ∧ x ⟨k.val, hkN⟩ = 0 ∧
    y ⟨k.val - 1, by omega⟩ = 0 ∧ y ⟨k.val, hkN⟩ = 1 ∧
    ∀ r : Fin N, r.val ≠ k.val - 1 → r.val ≠ k.val → y r = x r
  else x ⟨N - 1, by omega⟩ = 1 ∧ y ⟨N - 1, by omega⟩ = 0 ∧ ∀ r : Fin N, r.val ≠ N - 1 → y r = x r
lemma isTASEPStep_def {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    IsTASEPStep k x y = ∃ hN : 0 < N,
      if k.val = 0 then x ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 ∧ ∀ r : Fin N, r.val ≠ 0 → y r = x r
      else if hkN : k.val < N then x ⟨k.val - 1, by omega⟩ = 1 ∧ x ⟨k.val, hkN⟩ = 0 ∧
        y ⟨k.val - 1, by omega⟩ = 0 ∧ y ⟨k.val, hkN⟩ = 1 ∧
        ∀ r : Fin N, r.val ≠ k.val - 1 → r.val ≠ k.val → y r = x r
      else x ⟨N - 1, by omega⟩ = 1 ∧ y ⟨N - 1, by omega⟩ = 0 ∧
        ∀ r : Fin N, r.val ≠ N - 1 → y r = x r := by rfl
private lemma isTASEPStep_iff_forall {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    IsTASEPStep k x y ↔ 0 < N ∧ ∀ r : Fin N, if r.val = k.val then x r = 0 ∧ y r = 1
      else if r.val + 1 = k.val then x r = 1 ∧ y r = 0 else y r = x r := by
  by_cases hN : 0 < N; swap; · simp [IsTASEPStep, hN]
  rw [IsTASEPStep, exists_prop_of_true hN]; simp only [hN, true_and]; split_ifs with hk0 hkN
  · refine ⟨fun ⟨hx, hy, hr⟩ r ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with h1 h2; · rw [show r = ⟨0, hN⟩ from Fin.ext (h1.trans hk0)]; exact ⟨hx, hy⟩
      · omega
      · exact hr r (by omega)
    · have h0 : x ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 := by simpa [hk0] using h ⟨0, hN⟩
      exact ⟨h0.1, h0.2, fun r hr ↦ by simpa [hk0, hr] using h r⟩
  · refine ⟨fun ⟨hx1, hx2, hy1, hy2, hr⟩ r ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with h1 h2
      · rw [show r = ⟨k.val, hkN⟩ from Fin.ext h1]; exact ⟨hx2, hy2⟩
      · rw [show r = ⟨k.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact ⟨hx1, hy1⟩
      · exact hr r (by omega) h1
    · have a : x ⟨k.val - 1, by omega⟩ = 1 ∧ y ⟨k.val - 1, by omega⟩ = 0 := by
        simpa [show k.val - 1 ≠ k.val by omega, show k.val - 1 + 1 = k.val by omega] using
          h ⟨k.val - 1, by omega⟩
      have b : x ⟨k.val, hkN⟩ = 0 ∧ y ⟨k.val, hkN⟩ = 1 := by simpa using h ⟨k.val, hkN⟩
      exact ⟨a.1, b.1, a.2, b.2, fun r h1 h2 ↦ by
        simpa [h2, show r.val + 1 ≠ k.val by omega] using h r⟩
  · refine ⟨fun ⟨hx, hy, hr⟩ r ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with h1 h2; · omega
      · rw [show r = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact ⟨hx, hy⟩
      · exact hr r (by omega)
    · have a : x ⟨N - 1, by omega⟩ = 1 ∧ y ⟨N - 1, by omega⟩ = 0 := by
        simpa [show N - 1 ≠ k.val by omega, show N - 1 + 1 = k.val by omega] using
          h ⟨N - 1, by omega⟩
      exact ⟨a.1, a.2, fun r hr ↦ by
        simpa [show r.val ≠ k.val by omega, show r.val + 1 ≠ k.val by omega] using h r⟩
/-- Computable decidability of single-step open-TASEP transitions. -/
instance instDecidableIsTASEPStep {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    Decidable (IsTASEPStep k x y) :=
  decidable_of_iff (0 < N ∧ ∀ r : Fin N, if r.val = k.val then x r = 0 ∧ y r = 1
    else if r.val + 1 = k.val then x r = 1 ∧ y r = 0 else y r = x r)
    (by exact (isTASEPStep_iff_forall k x y).symm)
/-- No single-step transition exists on the empty `0`-site lattice. -/
@[simp] theorem not_isTASEPStep_zero (k : Fin 1) (x y : Config 0) : ¬ IsTASEPStep k x y :=
  fun ⟨hN, _⟩ ↦ Nat.not_lt_zero 0 hN
/-- Left-boundary injection transition characterization (`k = 0`, `0 < N`). -/
@[simp] theorem isTASEPStep_zero_iff {N : ℕ} (hN : 0 < N) (x y : Config N) :
    IsTASEPStep 0 x y ↔ x ⟨0, hN⟩ = 0 ∧ y ⟨0, hN⟩ = 1 ∧ ∀ r : Fin N, r.val ≠ 0 → y r = x r :=
  ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨hN, by simpa using h⟩⟩
/-- Characterization of a bulk hopping transition at `0 < k.val < N`. -/
theorem isTASEPStep_of_pos_of_lt {N : ℕ} {k : Fin (N + 1)} (hk0 : 0 < k.val) (hkN : k.val < N)
    (x y : Config N) : IsTASEPStep k x y ↔ x ⟨k.val - 1, by omega⟩ = 1 ∧ x ⟨k.val, hkN⟩ = 0 ∧
      y ⟨k.val - 1, by omega⟩ = 0 ∧ y ⟨k.val, hkN⟩ = 1 ∧
      ∀ r : Fin N, r.val ≠ k.val - 1 → r.val ≠ k.val → y r = x r :=
  ⟨fun ⟨_, h⟩ ↦ by simpa [show k.val ≠ 0 by omega, hkN] using h,
    fun h ↦ ⟨by omega, by simpa [show k.val ≠ 0 by omega, hkN] using h⟩⟩
/-- Right-boundary ejection transition characterization (`k = Fin.last N`, `0 < N`). -/
@[simp] theorem isTASEPStep_last_iff {N : ℕ} (hN : 0 < N) (x y : Config N) :
    IsTASEPStep (Fin.last N) x y ↔
      x ⟨N - 1, by omega⟩ = 1 ∧ y ⟨N - 1, by omega⟩ = 0 ∧ ∀ r : Fin N, r.val ≠ N - 1 → y r = x r :=
  ⟨fun ⟨_, h⟩ ↦ by simpa [hN.ne'] using h, fun h ↦ ⟨hN, by simpa [hN.ne'] using h⟩⟩
/-- Predicate asserting that transition `k` is enabled from configuration `x`. -/
def IsTASEPEnabled {N : ℕ} (k : Fin (N + 1)) (x : Config N) : Prop := ∃ y, IsTASEPStep k x y
lemma isTASEPEnabled_def {N : ℕ} (k : Fin (N + 1)) (x : Config N) :
    IsTASEPEnabled k x = ∃ y, IsTASEPStep k x y := by rfl
/-- Computable decidability of transition enabledness on `Config N`. -/
instance instDecidableIsTASEPEnabled {N : ℕ} (k : Fin (N + 1)) (x : Config N) :
    Decidable (IsTASEPEnabled k x) :=
  decidable_of_iff (∃ y, IsTASEPStep k x y) (by rw [isTASEPEnabled_def])
private lemma isTASEPEnabled_iff_forall {N : ℕ} (k : Fin (N + 1)) (x : Config N) :
    IsTASEPEnabled k x ↔ 0 < N ∧ ∀ r : Fin N,
      (r.val = k.val → x r = 0) ∧ (r.val + 1 = k.val → x r = 1) := by
  simp only [IsTASEPEnabled, isTASEPStep_iff_forall]
  refine ⟨fun ⟨_, hN, hr⟩ ↦ ⟨hN, fun r ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩, fun ⟨hN, hx⟩ ↦ ⟨fun r ↦
    if r.val = k.val then 1 else if r.val + 1 = k.val then 0 else x r, hN, fun r ↦ ?_⟩⟩ <;>
    [have := hr r; have := hr r; have := hx r] <;> grind
/-- No transition is enabled on the empty `0`-site lattice. -/
@[simp] theorem not_isTASEPEnabled_zero (k : Fin 1) (x : Config 0) : ¬ IsTASEPEnabled k x :=
  fun ⟨_, hy⟩ ↦ not_isTASEPStep_zero k x _ hy
/-- Left-boundary injection is enabled at `x` iff site `0` is empty. -/
@[simp] theorem isTASEPEnabled_zero_iff {N : ℕ} (hN : 0 < N) (x : Config N) :
    IsTASEPEnabled 0 x ↔ x ⟨0, hN⟩ = 0 := by
  rw [isTASEPEnabled_iff_forall]; refine ⟨fun ⟨_, h⟩ ↦ (h ⟨0, hN⟩).1 rfl,
    fun hx ↦ ⟨hN, fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ by simp at hr⟩⟩⟩
  rw [show r = ⟨0, hN⟩ from Fin.ext hr]; exact hx
/-- Bulk hop `k` (`0 < k.val < N`) is enabled at `x` iff `x (k - 1) = 1` and `x k = 0`. -/
theorem isTASEPEnabled_of_pos_of_lt {N : ℕ} {k : Fin (N + 1)} (hk0 : 0 < k.val)
    (hkN : k.val < N) (x : Config N) :
    IsTASEPEnabled k x ↔ x ⟨k.val - 1, by omega⟩ = 1 ∧ x ⟨k.val, hkN⟩ = 0 := by
  rw [isTASEPEnabled_iff_forall]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨(h ⟨k.val - 1, by omega⟩).2 (by dsimp; omega), (h ⟨k.val, hkN⟩).1 rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩⟩
  · rw [show r = ⟨k.val, hkN⟩ from Fin.ext hr]; exact h2
  · rw [show r = ⟨k.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact h1
/-- Right-boundary ejection is enabled at `x` iff site `N - 1` is occupied. -/
@[simp] theorem isTASEPEnabled_last_iff {N : ℕ} (hN : 0 < N) (x : Config N) :
    IsTASEPEnabled (Fin.last N) x ↔ x ⟨N - 1, by omega⟩ = 1 := by
  rw [isTASEPEnabled_iff_forall]
  refine ⟨fun ⟨_, h⟩ ↦ (h ⟨N - 1, by omega⟩).2 (by simp; omega),
    fun hx ↦ ⟨hN, fun r ↦ ⟨fun hr ↦ by simp at hr; omega, fun hr ↦ ?_⟩⟩⟩
  rw [show r = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; simp at hr; omega)]; exact hx
/-- No open-TASEP transition is a self-loop. -/
theorem IsTASEPStep.ne {N : ℕ} {k : Fin (N + 1)} {x y : Config N} (h : IsTASEPStep k x y) :
    x ≠ y := by
  obtain ⟨hN, hr⟩ := (isTASEPStep_iff_forall k x y).mp h; intro rfl
  by_cases hk : k.val < N <;> [have := hr ⟨k.val, hk⟩; have := hr ⟨N - 1, by omega⟩] <;> grind
/-- Firing a fixed generator `k` from `x` determines the arrival configuration uniquely. -/
theorem IsTASEPStep.eq_of_same_gen {N : ℕ} {k : Fin (N + 1)} {x y₁ y₂ : Config N}
    (h₁ : IsTASEPStep k x y₁) (h₂ : IsTASEPStep k x y₂) : y₁ = y₂ := by
  obtain ⟨_, hr₁⟩ := (isTASEPStep_iff_forall k x y₁).mp h₁
  obtain ⟨_, hr₂⟩ := (isTASEPStep_iff_forall k x y₂).mp h₂
  funext r; have := hr₁ r; have := hr₂ r; grind
/-- Any pair of configurations `(x, y)` is connected by at most one generator `k`. -/
theorem IsTASEPStep.gen_eq_of_same_endpoints {N : ℕ} {k₁ k₂ : Fin (N + 1)} {x y : Config N}
    (h₁ : IsTASEPStep k₁ x y) (h₂ : IsTASEPStep k₂ x y) : k₁ = k₂ := by
  obtain ⟨_, hr₁⟩ := (isTASEPStep_iff_forall k₁ x y).mp h₁
  obtain ⟨_, hr₂⟩ := (isTASEPStep_iff_forall k₂ x y).mp h₂
  ext; by_cases h1 : k₁.val < N
  · have := hr₁ ⟨k₁.val, h1⟩; have := hr₂ ⟨k₁.val, h1⟩; grind
  · by_cases h2 : k₂.val < N <;> [skip; omega]; have := hr₁ ⟨k₂.val, h2⟩
    have := hr₂ ⟨k₂.val, h2⟩; grind
/-- Site-embedding of boundary `2 × 2` matrices `L, R` and bulk `4 × 4` matrix `M` at bond `k`. -/
noncomputable def embedLocalGen (N : ℕ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  if hN : 0 < N then
    if hk0 : k.val = 0 then
      have hp : 2 * 2 ^ (N - 1) = 2 ^ N := by cases N <;> [omega; simp [pow_succ']]
      Matrix.reindex (finCongr hp) (finCongr hp) (kroneckerFin L (kroneckerPow 1 (N - 1)))
    else if hkN : k.val < N then
      have hp : 2 ^ (k.val - 1) * (4 * 2 ^ (N - 1 - k.val)) = 2 ^ N := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
      Matrix.reindex (finCongr hp) (finCongr hp) (kroneckerFin (kroneckerPow 1 (k.val - 1))
        (kroneckerFin M (kroneckerPow 1 (N - 1 - k.val))))
    else
      have hp : 2 ^ (N - 1) * 2 = 2 ^ N := by cases N <;> [omega; simp [pow_succ]]
      Matrix.reindex (finCongr hp) (finCongr hp) (kroneckerFin (kroneckerPow 1 (N - 1)) R)
  else 0
private lemma embedLocalGen_sub (N : ℕ) (L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ) (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin (N + 1)) :
    embedLocalGen N (L₁ - L₂) (M₁ - M₂) (R₁ - R₂) k =
      embedLocalGen N L₁ M₁ R₁ k - embedLocalGen N L₂ M₂ R₂ k := by
  ext; dsimp only [embedLocalGen]; split_ifs <;> simp [kroneckerFin, sub_mul, mul_sub]
/-- Inhomogeneous sitewise TASEP generator `h_k` at bond/boundary `k` (`0` when `N = 0`). -/
noncomputable def siteGen (N : ℕ) (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  θ k • embedLocalGen N localLeftGen localHopGen localRightGen k
lemma siteGen_def (N : ℕ) (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    siteGen N θ k = θ k • embedLocalGen N localLeftGen localHopGen localRightGen k := by rfl
/-- Full inhomogeneous open-TASEP infinitesimal generator `H = \sum_{k=0}^N h_k`. -/
noncomputable def tasepGen (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := ∑ k : Fin (N + 1), siteGen N θ k
lemma tasepGen_def (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    tasepGen N θ = ∑ k : Fin (N + 1), siteGen N θ k := by rfl
/-- Homogeneous sitewise TASEP generator `h_k` with unit transition rates `\theta_k = 1`. -/
noncomputable def homSiteGen (N : ℕ) (k : Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := siteGen N (fun _ ↦ 1) k
lemma homSiteGen_def (N : ℕ) (k : Fin (N + 1)) : homSiteGen N k = siteGen N (fun _ ↦ 1) k := by rfl
/-- Each inhomogeneous sitewise generator is `\theta_k` times the homogeneous generator. -/
theorem siteGen_eq_smul_homSiteGen (N : ℕ) (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    siteGen N θ k = θ k • homSiteGen N k := by simp [homSiteGen, siteGen]
/-- Homogeneous open-TASEP system generator `H_N = \sum_{k=0}^N h_k` with unit rates. -/
noncomputable def homTasepGen (N : ℕ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  tasepGen N (fun _ ↦ 1)
lemma homTasepGen_def (N : ℕ) : homTasepGen N = tasepGen N (fun _ ↦ 1) := by rfl
/-- Unsigned diagonal part `h_k^{(1)}` of the homogeneous sitewise generator. -/
noncomputable def homSiteGenDiag (N : ℕ) (k : Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := embedLocalGen N (Matrix.single 0 0 1)
  (kroneckerFin (Matrix.single (1 : Fin 2) 1 1) (Matrix.single (0 : Fin 2) 0 1))
  (Matrix.single 1 1 1) k
/-- Off-diagonal transition part `h_k^{(2)}` of the homogeneous sitewise generator. -/
noncomputable def homSiteGenOffDiag (N : ℕ) (k : Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := embedLocalGen N (Matrix.single 1 0 1)
  (kroneckerFin (Matrix.single (0 : Fin 2) 1 1) (Matrix.single (1 : Fin 2) 0 1))
  (Matrix.single 0 1 1) k
/-- Diagonal/off-diagonal Kronecker decomposition `h_k = h_k^{(2)} - h_k^{(1)}`. -/
theorem homSiteGen_eq_offDiag_sub_diag (N : ℕ) (k : Fin (N + 1)) :
    homSiteGen N k = homSiteGenOffDiag N k - homSiteGenDiag N k := by
  rw [homSiteGen, siteGen, one_smul, homSiteGenOffDiag, homSiteGenDiag, ← embedLocalGen_sub]; rfl
private lemma finCongr_symm_idxEquiv {m n N : ℕ} (h : m + n = N) (hp : 2 ^ m * 2 ^ n = 2 ^ N)
    (y : Config N) : (finCongr hp).symm (idxEquiv N y) = finProdFinEquiv
      (idxEquiv m (fun i ↦ y ⟨i.val, by omega⟩), idxEquiv n (fun j ↦ y ⟨m + j.val, by omega⟩)) := by
  subst h; apply (finCongr hp).injective; ext; rw [Equiv.apply_symm_apply, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val, idxEquiv_apply_val, idxEquiv_apply_val,
    idxEquiv_apply_val, idxVal_add]
  change idxVal (y ∘ Fin.castAdd n) * 2 ^ n + idxVal (y ∘ Fin.natAdd m) =
    idxVal (y ∘ Fin.natAdd m) + 2 ^ n * idxVal (y ∘ Fin.castAdd n); ring
private lemma reindex_kroneckerFin_chain {m n N : ℕ} (h : m + n = N) (hp : 2 ^ m * 2 ^ n = 2 ^ N)
    (d₁ : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (d₂ : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.reindex (finCongr hp) (finCongr hp)
      (kroneckerFin (kroneckerChain d₁) (kroneckerChain d₂)) = kroneckerChain fun r : Fin N ↦
        if hr : r.val < m then d₁ ⟨r.val, hr⟩ else d₂ ⟨r.val - m, by omega⟩ := by
  subst h; apply matrix_ext_idxEquiv; intro y x; rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm_idxEquiv rfl hp y, finCongr_symm_idxEquiv rfl hp x, kroneckerFin_finProdFinEquiv,
    kroneckerChain_idxEquiv, kroneckerChain_idxEquiv, kroneckerChain_idxEquiv, Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ by simp [Fin.val_castAdd, i.isLt]; rfl)
    (prod_congr rfl fun j _ ↦ ?_)
  simp only [Fin.val_natAdd, show ¬ m + j.val < m by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
private lemma kroneckerFin_reindex_right {m n n' : ℕ} (hn : n = n') (A : Matrix (Fin m) _ ℝ)
    (B : Matrix (Fin n) _ ℝ) : kroneckerFin A (Matrix.reindex (finCongr hn) (finCongr hn) B) =
      Matrix.reindex (finCongr (congrArg (m * ·) hn)) (finCongr (congrArg (m * ·) hn))
        (kroneckerFin A B) := by subst hn; rfl
private lemma reindex_finCongr_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : Matrix _ _ ℝ) :
    Matrix.reindex (finCongr h2) (finCongr h2) (Matrix.reindex (finCongr h1) (finCongr h1) X) =
      Matrix.reindex (finCongr (h1.trans h2)) (finCongr (h1.trans h2)) X := by subst h1 h2; rfl
private noncomputable def siteChain (N : ℕ) (k : Fin (N + 1)) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  kroneckerChain fun r : Fin N ↦ if r.val = k.val then A₂ else if r.val + 1 = k.val then A₁ else 1
private lemma embedLocalGen_eq_chain {N : ℕ} (hN : 0 < N) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin (N + 1)) : embedLocalGen N M₂ (kroneckerFin M₁ M₂) M₁ k = siteChain N k M₁ M₂ := by
  have h1 (A : Matrix (Fin 2) (Fin 2) ℝ) : A = kroneckerChain (fun _ : Fin 1 ↦ A) := by
    apply matrix_ext_idxEquiv (N := 1); intro y x; rw [kroneckerChain_idxEquiv, Fin.prod_univ_one]
    congr 1 <;> (apply Fin.ext; rw [idxEquiv_apply_val, idxVal, Fin.sum_univ_one]; simp)
  have h2 : kroneckerFin M₁ M₂ = kroneckerChain ![M₁, M₂] := by
    apply matrix_ext_idxEquiv (N := 2); intro y x
    have hc (z : Config 2) : idxEquiv 2 z = finProdFinEquiv (z 0, z 1) := Fin.ext (by
      rw [idxEquiv_apply_val, idxVal, Fin.sum_univ_two, finProdFinEquiv_apply_val]
      simp [Nat.mul_comm, Nat.add_comm])
    rw [kroneckerChain_idxEquiv, Fin.prod_univ_two, hc y, hc x, kroneckerFin_finProdFinEquiv]; rfl
  have hkr {m n : ℕ} (d₁ : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (d₂ : Fin n → _) :
      kroneckerFin (kroneckerChain d₁) (kroneckerChain d₂) =
        Matrix.reindex (finCongr (pow_add 2 m n)) (finCongr (pow_add 2 m n))
          (kroneckerChain fun r : Fin (m + n) ↦
            if hr : r.val < m then d₁ ⟨r.val, hr⟩ else d₂ ⟨r.val - m, by omega⟩) := by
    rw [← reindex_kroneckerFin_chain rfl (pow_add 2 m n).symm, reindex_finCongr_trans]; simp
  dsimp only [embedLocalGen, siteChain]; simp only [hN, ↓reduceDIte]; split_ifs with hk0 hkN
  · conv_lhs => rw [h1 M₂, kroneckerPow_eq_kroneckerChain]
    rw [reindex_kroneckerFin_chain (m := 1) (n := N - 1) (by omega) _]; congr 1; ext r; simp [hk0]
  · conv_lhs => rw [kroneckerPow_eq_kroneckerChain, kroneckerPow_eq_kroneckerChain, h2]
    rw [hkr, kroneckerFin_reindex_right, reindex_finCongr_trans,
      reindex_kroneckerFin_chain (by omega) _]; congr 1; ext r; by_cases hlt : r.val < k.val - 1
    · simp [hlt, show r.val ≠ k.val by omega, show r.val + 1 ≠ k.val by omega]
    · simp only [hlt, ↓reduceDIte]; by_cases hlt2 : r.val - (k.val - 1) < 2
      · simp only [hlt2, ↓reduceDIte]; by_cases heq1 : r.val + 1 = k.val
        · rw [show (⟨r.val - (k.val - 1), hlt2⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
          simp [heq1, show r.val ≠ k.val by omega]
        · rw [show (⟨r.val - (k.val - 1), hlt2⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
          simp [show r.val = k.val by omega]
      · simp [hlt2, show r.val ≠ k.val by omega, show r.val + 1 ≠ k.val by omega]
  · conv_lhs => rw [kroneckerPow_eq_kroneckerChain, h1 M₁]
    rw [reindex_kroneckerFin_chain (m := N - 1) (n := 1) (by omega) _]; congr 1; funext r
    have hkN' : k.val = N := by omega
    by_cases hlt : r.val < N - 1
    · simp [hlt, hkN', show r.val ≠ N by omega, show r.val + 1 ≠ N by omega]
    · simp [hlt, hkN', show r.val ≠ N by omega, show r.val + 1 = N by omega]
/-- Kronecker-chain representation of `homSiteGenOffDiag N k` for `0 < N`. -/
theorem homSiteGenOffDiag_eq_kroneckerChain {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    homSiteGenOffDiag N k = kroneckerChain fun r : Fin N ↦ if r.val = k.val then
      Matrix.single 1 0 1 else if r.val + 1 = k.val then Matrix.single 0 1 1 else 1 :=
  embedLocalGen_eq_chain hN (Matrix.single 0 1 1) (Matrix.single 1 0 1) k
/-- Kronecker-chain representation of `homSiteGenDiag N k` for `0 < N`. -/
theorem homSiteGenDiag_eq_kroneckerChain {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    homSiteGenDiag N k = kroneckerChain fun r : Fin N ↦ if r.val = k.val then
      Matrix.single 0 0 1 else if r.val + 1 = k.val then Matrix.single 1 1 1 else 1 :=
  embedLocalGen_eq_chain hN (Matrix.single 1 1 1) (Matrix.single 0 0 1) k
/-- Entry formula for the off-diagonal sitewise generator `homSiteGenOffDiag`. -/
@[simp] theorem homSiteGenOffDiag_idxEquiv {N : ℕ} (k : Fin (N + 1)) (y x : Config N) :
    homSiteGenOffDiag N k (idxEquiv N y) (idxEquiv N x) = if IsTASEPStep k x y then 1 else 0 := by
  by_cases hN : 0 < N
  · rw [homSiteGenOffDiag_eq_kroneckerChain hN, kroneckerChain_idxEquiv]
    have hf (r : Fin N) : (if r.val = k.val then Matrix.single (1 : Fin 2) 0 (1 : ℝ)
        else if r.val + 1 = k.val then Matrix.single 0 1 1 else 1) (y r) (x r) =
        if (if r.val = k.val then x r = 0 ∧ y r = 1 else if r.val + 1 = k.val then x r = 1 ∧ y r = 0
          else y r = x r) then 1 else 0 := by
      by_cases h1 : r.val = k.val; · simp [h1, Matrix.single]; grind
      · by_cases h2 : r.val + 1 = k.val <;>
          [(simp [h1, h2, Matrix.single]; grind); simp [h1, h2, Matrix.one_apply]]
    simp_rw [hf, prod_boole]; simp [isTASEPStep_iff_forall, hN]
  · simp [homSiteGenOffDiag, embedLocalGen, hN, IsTASEPStep]
/-- Entry formula for the unsigned diagonal sitewise generator `homSiteGenDiag`. -/
@[simp] theorem homSiteGenDiag_idxEquiv {N : ℕ} (k : Fin (N + 1)) (y x : Config N) :
    homSiteGenDiag N k (idxEquiv N y) (idxEquiv N x) =
      if x = y ∧ IsTASEPEnabled k x then 1 else 0 := by
  by_cases hN : 0 < N
  · rw [homSiteGenDiag_eq_kroneckerChain hN, kroneckerChain_idxEquiv]
    have hf (r : Fin N) : (if r.val = k.val then Matrix.single (0 : Fin 2) 0 (1 : ℝ)
        else if r.val + 1 = k.val then Matrix.single 1 1 1 else 1) (y r) (x r) =
        if (x r = y r ∧ (r.val = k.val → x r = 0) ∧ (r.val + 1 = k.val → x r = 1)) then 1
        else 0 := by
      by_cases h1 : r.val = k.val; · simp [h1, Matrix.single]; grind
      · by_cases h2 : r.val + 1 = k.val <;>
          [(simp [h1, h2, Matrix.single]; grind); simp [h1, h2, Matrix.one_apply, eq_comm]]
    simp_rw [hf, prod_boole]; simp [isTASEPEnabled_iff_forall, hN, funext_iff, forall_and]
  · simp [homSiteGenDiag, embedLocalGen, hN, IsTASEPEnabled, IsTASEPStep]
/-- Entry formula for the inhomogeneous sitewise generator `siteGen N θ k`. -/
@[simp] theorem siteGen_idxEquiv {N : ℕ} (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) (y x : Config N) :
    siteGen N θ k (idxEquiv N y) (idxEquiv N x) =
      if IsTASEPStep k x y then θ k else if x = y ∧ IsTASEPEnabled k x then -θ k else 0 := by
  rw [siteGen_eq_smul_homSiteGen, Matrix.smul_apply, homSiteGen_eq_offDiag_sub_diag,
    Matrix.sub_apply, homSiteGenOffDiag_idxEquiv, homSiteGenDiag_idxEquiv, smul_eq_mul]
  by_cases hs : IsTASEPStep k x y; · simp [hs, hs.ne]
  · by_cases hd : x = y ∧ IsTASEPEnabled k x <;> [rcases hd with ⟨rfl, hen⟩; skip] <;> simp [*]
/-- Entry formula for the homogeneous sitewise generator `homSiteGen N k`. -/
@[simp] theorem homSiteGen_idxEquiv {N : ℕ} (k : Fin (N + 1)) (y x : Config N) :
    homSiteGen N k (idxEquiv N y) (idxEquiv N x) =
      if IsTASEPStep k x y then 1 else if x = y ∧ IsTASEPEnabled k x then -1 else 0 := by
  simp [homSiteGen]
/-! ### 4. Algebraic relations of the sitewise generators -/
private lemma siteChain_mul_same {N : ℕ} (k : Fin (N + 1)) (A₁ A₂ B₁ B₂ : _) :
    siteChain N k A₁ A₂ * siteChain N k B₁ B₂ = siteChain N k (A₁ * B₁) (A₂ * B₂) := by
  simp only [siteChain, kroneckerChain_mul]; congr 1; funext r; split_ifs <;> simp
private lemma siteChain_zero {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) : siteChain N k 0 0 = 0 := by
  by_cases hk : k.val < N; · exact kroneckerChain_eq_zero ⟨k.val, hk⟩ (by simp)
  · exact kroneckerChain_eq_zero ⟨N - 1, by omega⟩ (by
      simp [show N - 1 ≠ k.val by omega, show N - 1 + 1 = k.val by omega])
/-- Idempotent-up-to-sign identity `h_k^2 = -h_k` for homogeneous sitewise generators. -/
@[simp] theorem homSiteGen_sq {N : ℕ} (k : Fin (N + 1)) :
    homSiteGen N k * homSiteGen N k = -homSiteGen N k := by
  by_cases hN : 0 < N
  · rw [homSiteGen_eq_offDiag_sub_diag, homSiteGenOffDiag, homSiteGenDiag,
      embedLocalGen_eq_chain hN, embedLocalGen_eq_chain hN, mul_sub, sub_mul, sub_mul,
      siteChain_mul_same, siteChain_mul_same, siteChain_mul_same, siteChain_mul_same]
    simp only [Matrix.single_mul_single_of_ne _ _ _ _ one_ne_zero,
      Matrix.single_mul_single_of_ne _ _ _ _ zero_ne_one, Matrix.single_mul_single_same, mul_one,
      siteChain_zero hN]; abel
  · simp [homSiteGen, siteGen, embedLocalGen, hN]
private lemma siteGen_sq {N : ℕ} (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    siteGen N θ k * siteGen N θ k = (-θ k) • siteGen N θ k := by
  rw [siteGen_eq_smul_homSiteGen, smul_mul_smul_comm, homSiteGen_sq, smul_neg, ← neg_smul,
    smul_smul]; congr 1; ring
/-- Power identity `h_k^m = (-1)^{m-1} \theta_k^{m-1} h_k` for all `1 ≤ m`. -/
theorem siteGen_pow {N : ℕ} (θ : Fin (N + 1) → ℝ) (k : Fin (N + 1)) {m : ℕ} (hm : 1 ≤ m) :
    siteGen N θ k ^ m = ((-1 : ℝ) ^ (m - 1) * θ k ^ (m - 1)) • siteGen N θ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ih (by omega), smul_mul_assoc, siteGen_sq, smul_smul]
    congr 1; simp only [Nat.add_sub_cancel, pow_succ]; ring
private lemma siteGen_cubic_of_chains {N : ℕ} (hN : 0 < N) (θ : Fin (N + 1) → ℝ) {k k' : _}
    (hd : ∀ B₁ B₂, B₁ = Matrix.single 0 1 1 ∨ B₁ = Matrix.single 1 1 1 →
      B₂ = Matrix.single 1 0 1 ∨ B₂ = Matrix.single 0 0 1 →
      siteChain N k' B₁ B₂ * siteChain N k (Matrix.single 1 1 1) (Matrix.single 0 0 1) = 0)
    (ho : ∀ A₁ A₂ B₁ B₂, A₁ = Matrix.single 0 1 1 ∨ A₁ = Matrix.single 1 1 1 →
      A₂ = Matrix.single 1 0 1 ∨ A₂ = Matrix.single 0 0 1 → siteChain N k A₁ A₂ *
        siteChain N k' B₁ B₂ * siteChain N k (Matrix.single 0 1 1) (Matrix.single 1 0 1) = 0) :
    siteGen N θ k * siteGen N θ k' * siteGen N θ k = 0 := by
  suffices h : homSiteGen N k * homSiteGen N k' * homSiteGen N k = 0 by
    rw [siteGen_eq_smul_homSiteGen N θ k, siteGen_eq_smul_homSiteGen N θ k',
      smul_mul_smul_comm, smul_mul_smul_comm, h, smul_zero]
  rw [homSiteGen_eq_offDiag_sub_diag N k, homSiteGen_eq_offDiag_sub_diag N k', homSiteGenOffDiag,
    homSiteGenDiag, homSiteGenOffDiag, homSiteGenDiag, embedLocalGen_eq_chain hN,
    embedLocalGen_eq_chain hN, embedLocalGen_eq_chain hN, embedLocalGen_eq_chain hN]
  let D := siteChain N k (Matrix.single 1 1 1) (Matrix.single 0 0 1)
  have hD : (siteChain N k' (Matrix.single 0 1 1) (Matrix.single 1 0 1) -
      siteChain N k' (Matrix.single 1 1 1) (Matrix.single 0 0 1)) * D = 0 := by
    rw [sub_mul, hd _ _ (.inl rfl) (.inl rfl), hd _ _ (.inr rfl) (.inr rfl), sub_zero]
  have ho1 (B₁ B₂) := ho _ _ B₁ B₂ (.inl rfl) (.inl rfl)
  have ho2 (B₁ B₂) := ho _ _ B₁ B₂ (.inr rfl) (.inr rfl)
  rw [mul_sub, mul_assoc _ _ D, hD, mul_zero, sub_zero]
  simp only [mul_sub, sub_mul, ho1, ho2, sub_zero]
/-- Bulk cubic vanishing relation `h_k h_{k+1} h_k = 0` for `0 < k < N`. -/
theorem siteGen_mul_succ_mul_self_eq_zero {N : ℕ} (θ : Fin (N + 1) → ℝ)
    {k k' : Fin (N + 1)} (hk0 : 0 < k.val) (hkN : k.val < N) (hkk' : k'.val = k.val + 1) :
    siteGen N θ k * siteGen N θ k' * siteGen N θ k = 0 := by
  refine siteGen_cubic_of_chains (by omega) θ (fun B₁ B₂ hB _ ↦ ?_) (fun A₁ A₂ B₁ B₂ hA _ ↦ ?_)
  · rw [siteChain, siteChain, kroneckerChain_mul]; refine kroneckerChain_eq_zero ⟨k.val, hkN⟩ ?_
    rcases hB with rfl | rfl <;> simp [show k.val ≠ k'.val by omega, hkk'.symm]
  · simp only [siteChain, kroneckerChain_mul]; refine kroneckerChain_eq_zero ⟨k.val - 1, by omega⟩
      (by rcases hA with rfl | rfl <;> (simp [show k.val - 1 ≠ k.val by omega,
        show k.val - 1 + 1 = k.val by omega, show k.val - 1 ≠ k'.val by omega]; omega))
/-- Bulk cubic vanishing relation `h_k h_{k-1} h_k = 0` for `0 < k < N`. -/
theorem siteGen_mul_pred_mul_self_eq_zero {N : ℕ} (θ : Fin (N + 1) → ℝ)
    {k k' : Fin (N + 1)} (hk0 : 0 < k.val) (hkN : k.val < N) (hkk' : k'.val + 1 = k.val) :
    siteGen N θ k * siteGen N θ k' * siteGen N θ k = 0 := by
  refine siteGen_cubic_of_chains (by omega) θ (fun B₁ B₂ _ hB ↦ ?_) (fun A₁ A₂ B₁ B₂ _ hA ↦ ?_)
  · simp only [siteChain, kroneckerChain_mul]; refine kroneckerChain_eq_zero ⟨k.val - 1, by omega⟩
      (by rcases hB with rfl | rfl <;> (simp [show k.val - 1 = k'.val by omega, hkk']; omega))
  · simp only [siteChain, kroneckerChain_mul]; refine kroneckerChain_eq_zero ⟨k.val, hkN⟩ (by
      rcases hA with rfl | rfl <;>
        simp [show k.val ≠ k'.val by omega, show k.val + 1 ≠ k'.val by omega])
/-- Boundary sharpness check: at `k = 0`, `h_1 h_2 h_1 ≠ 0` on `N = 2`. -/
theorem homSiteGen_two_zero_mul_one_mul_zero_ne_zero :
    homSiteGen 2 0 * homSiteGen 2 1 * homSiteGen 2 0 ≠ 0 := by
  intro h; have h30 := congrArg (fun M ↦ M 3 0) h
  simp [homSiteGen, siteGen, embedLocalGen, localLeftGen, localHopGen_eq_single_sub_single,
    kroneckerFin, finProdFinEquiv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single,
    Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat] at h30
/-- Sitewise generators at non-adjacent bonds/boundaries (`|i - j| > 1`) commute. -/
theorem commute_siteGen_of_dist_gt_one {N : ℕ} (θ : Fin (N + 1) → ℝ) {i j : Fin (N + 1)}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) : Commute (siteGen N θ i) (siteGen N θ j) := by
  by_cases hN : 0 < N
  · rw [siteGen_eq_smul_homSiteGen, siteGen_eq_smul_homSiteGen]
    refine ((?_ : Commute (homSiteGen N i) (homSiteGen N j)).smul_left (θ i)).smul_right (θ j)
    rw [homSiteGen_eq_offDiag_sub_diag, homSiteGen_eq_offDiag_sub_diag, homSiteGenOffDiag,
      homSiteGenDiag, homSiteGenOffDiag, homSiteGenDiag, embedLocalGen_eq_chain hN,
      embedLocalGen_eq_chain hN, embedLocalGen_eq_chain hN, embedLocalGen_eq_chain hN]
    have hij' : i.val + 1 < j.val ∨ j.val + 1 < i.val := by rw [lt_abs] at hij; omega
    have hc (A₁ A₂ B₁ B₂ : _) : Commute (siteChain N i A₁ A₂) (siteChain N j B₁ B₂) := by
      rw [Commute, SemiconjBy, siteChain, siteChain, kroneckerChain_mul, kroneckerChain_mul]
      congr 1; funext r; by_cases hi : r.val = i.val ∨ r.val + 1 = i.val
      · simp only [show r.val ≠ j.val by omega, show r.val + 1 ≠ j.val by omega, ↓reduceIte,
          mul_one, one_mul]
      · push Not at hi; simp only [hi.1, hi.2, ↓reduceIte, mul_one, one_mul]
    exact ((hc _ _ _ _).sub_left (hc _ _ _ _)).sub_right ((hc _ _ _ _).sub_left (hc _ _ _ _))
  · simp [siteGen, embedLocalGen, hN, Commute, SemiconjBy]
/-- Commutator form `[h_i, h_j] = 0` for non-adjacent sitewise generators (`|i - j| > 1`). -/
theorem siteGen_mul_sub_mul_eq_zero_of_dist_gt_one {N : ℕ} (θ : Fin (N + 1) → ℝ)
    {i j : Fin (N + 1)} (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    siteGen N θ i * siteGen N θ j - siteGen N θ j * siteGen N θ i = 0 :=
  sub_eq_zero.mpr (commute_siteGen_of_dist_gt_one θ hij).eq
/-! ### 5. TASEP digraph, Laplacian decomposition, walk counts, and transition matrix -/
/-- Directed configuration graph `G_N` of the open TASEP on `Config N`. -/
def tasepDigraph (N : ℕ) : Digraph (Config N) := ⟨fun x y ↦ ∃ k : Fin (N + 1), IsTASEPStep k x y⟩
lemma tasepDigraph_def (N : ℕ) : tasepDigraph N = ⟨fun x y ↦ ∃ k, IsTASEPStep k x y⟩ := by rfl
/-- Adjacency in `tasepDigraph N` holds iff some generator `k` steps `x` to `y`. -/
@[simp] theorem tasepDigraph_adj {N : ℕ} (x y : Config N) :
    (tasepDigraph N).Adj x y ↔ ∃ k : Fin (N + 1), IsTASEPStep k x y := by rfl
/-- Computable decidability of adjacency in `tasepDigraph N`. -/
instance instDecidableRelTasepDigraphAdj (N : ℕ) : DecidableRel (tasepDigraph N).Adj :=
  fun x y ↦ decidable_of_iff (∃ k : Fin (N + 1), IsTASEPStep k x y) (by simp)
/-- The open-TASEP configuration digraph has no self-loops. -/
theorem tasepDigraph_isLoopless (N : ℕ) : (tasepDigraph N).IsLoopless := fun _ ⟨_, hk⟩ ↦ hk.ne rfl
/-- Weighted transition rate matrix `A` of the open TASEP. -/
noncomputable def transitionRateMatrix (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := Matrix.of fun i j ↦
  ∑ k : Fin (N + 1), if IsTASEPStep k ((idxEquiv N).symm j) ((idxEquiv N).symm i) then θ k else 0
lemma transitionRateMatrix_def (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    transitionRateMatrix N θ = Matrix.of fun i j ↦ ∑ k : Fin (N + 1),
      if IsTASEPStep k ((idxEquiv N).symm j) ((idxEquiv N).symm i) then θ k else 0 := by rfl
/-- Entry of `transitionRateMatrix N θ` on configuration indices. -/
@[simp] theorem transitionRateMatrix_idxEquiv (N : ℕ) (θ : Fin (N + 1) → ℝ) (y x : Config N) :
    transitionRateMatrix N θ (idxEquiv N y) (idxEquiv N x) =
      ∑ k : Fin (N + 1), if IsTASEPStep k x y then θ k else 0 := by simp [transitionRateMatrix]
/-- With unit rates, `transitionRateMatrix` is the `{0, 1}` transpose adjacency matrix of `G_N`. -/
theorem transitionRateMatrix_ones_idxEquiv (N : ℕ) (y x : Config N) :
    transitionRateMatrix N (fun _ ↦ 1) (idxEquiv N y) (idxEquiv N x) =
      if (tasepDigraph N).Adj x y then 1 else 0 := by
  rw [transitionRateMatrix_idxEquiv]; by_cases hadj : (tasepDigraph N).Adj x y
  · obtain ⟨k₀, hk₀⟩ := hadj; simp [show ∀ k, IsTASEPStep k x y ↔ k = k₀ from
      fun k ↦ ⟨fun hk ↦ hk.gen_eq_of_same_endpoints hk₀, fun hk ↦ hk ▸ hk₀⟩]
  · simp only [hadj, ↓reduceIte]; exact sum_eq_zero fun k _ ↦ by
      simp [show ¬ IsTASEPStep k x y from fun h ↦ hadj ⟨k, h⟩]
/-- Weighted out-degree diagonal matrix `D` of the open TASEP. -/
noncomputable def outDegreeMatrix (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := Matrix.diagonal fun i ↦
  ∑ k : Fin (N + 1), if IsTASEPEnabled k ((idxEquiv N).symm i) then θ k else 0
lemma outDegreeMatrix_def (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    outDegreeMatrix N θ = Matrix.diagonal fun i ↦
      ∑ k : Fin (N + 1), if IsTASEPEnabled k ((idxEquiv N).symm i) then θ k else 0 := by rfl
/-- Entry of `outDegreeMatrix N θ` on configuration indices. -/
@[simp] theorem outDegreeMatrix_idxEquiv (N : ℕ) (θ : Fin (N + 1) → ℝ) (y x : Config N) :
    outDegreeMatrix N θ (idxEquiv N y) (idxEquiv N x) =
      if y = x then ∑ k : Fin (N + 1), if IsTASEPEnabled k x then θ k else 0 else 0 := by
  simp only [outDegreeMatrix, Matrix.diagonal_apply, (idxEquiv N).injective.eq_iff]
  split_ifs with h <;> [subst h; rfl]; simp
/-- Diagonal entry of `outDegreeMatrix` at unit rates equals the out-degree in `tasepDigraph N`. -/
theorem outDegreeMatrix_ones_idxEquiv_diag (N : ℕ) (x : Config N) :
    outDegreeMatrix N (fun _ ↦ 1) (idxEquiv N x) (idxEquiv N x) =
      ((tasepDigraph N).outDegree x : ℝ) := by
  rw [outDegreeMatrix_idxEquiv, Digraph.outDegree_eq_card_filter]; simp only [↓reduceIte, sum_boole]
  congr 1; refine card_bij (fun k hk ↦ (mem_filter.mp hk).2.choose)
    (fun k hk ↦ mem_filter.mpr ⟨mem_univ _, k, (mem_filter.mp hk).2.choose_spec⟩)
    (fun _ hk₁ _ hk₂ heq ↦ (mem_filter.mp hk₁).2.choose_spec.gen_eq_of_same_endpoints
      (heq ▸ (mem_filter.mp hk₂).2.choose_spec)) fun y hy ↦ ?_
  obtain ⟨k, hk⟩ := (mem_filter.mp hy).2; have hen : IsTASEPEnabled k x := ⟨y, hk⟩
  exact ⟨k, mem_filter.mpr ⟨mem_univ _, hen⟩, hen.choose_spec.eq_of_same_gen hk⟩
/-- Graph-Laplacian decomposition `H = A - D` of the open-TASEP infinitesimal generator. -/
theorem tasepGen_eq_transitionRate_sub_outDegree (N : ℕ) (θ : Fin (N + 1) → ℝ) :
    tasepGen N θ = transitionRateMatrix N θ - outDegreeMatrix N θ := by
  apply matrix_ext_idxEquiv; intro y x; simp only [tasepGen, Matrix.sum_apply, Matrix.sub_apply,
    transitionRateMatrix_idxEquiv, outDegreeMatrix_idxEquiv, siteGen_eq_smul_homSiteGen,
    homSiteGen_eq_offDiag_sub_diag, Matrix.smul_apply, homSiteGenOffDiag_idxEquiv,
    homSiteGenDiag_idxEquiv, smul_eq_mul, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  by_cases hxy : y = x <;> [subst hxy; skip] <;> simp [*, Ne.symm]
/-- Number `W(x, y, n)` of directed walks of length `n` from `x` to `y` in `tasepDigraph N`. -/
noncomputable def walkCount (N : ℕ) (x y : Config N) (n : ℕ) : ℕ :=
  Nat.card {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = n}
lemma walkCount_def (N : ℕ) (x y : Config N) (n : ℕ) : walkCount N x y n =
    Nat.card {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = n} := by rfl
private def arrowWalkSuccRightEquiv (N : ℕ) (x y : Config N) (n : ℕ) :
    {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = n + 1} ≃
      Σ z : Config N, {p' : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x z // p'.length = n} ×
        (tasepDigraph N).AdjHom z y where
  toFun p := match y, p.1, p.2 with
    | _, @Quiver.Path.nil _ .(_) _, hp => nomatch hp
    | _, @Quiver.Path.cons _ .(_) _ z _ p' e, hp => ⟨z, ⟨p', Nat.succ.inj hp⟩, e⟩
  invFun s := ⟨s.2.1.1.cons s.2.2, congrArg Nat.succ s.2.1.2⟩
  left_inv := fun ⟨p, hp⟩ ↦ by cases p with | nil => cases hp | cons _ _ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl
private lemma subsingleton_arrowWalk_zero (N : ℕ) (x y : Config N) :
    Subsingleton {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = 0} :=
  ⟨fun ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ ↦ by
    obtain rfl := @Quiver.Path.eq_of_length_zero _ ⟨(tasepDigraph N).AdjHom⟩ x y p₁ h₁
    exact Subtype.ext ((@Quiver.Path.eq_nil_of_length_zero _ ⟨(tasepDigraph N).AdjHom⟩ x p₁
      h₁).trans (@Quiver.Path.eq_nil_of_length_zero _ ⟨(tasepDigraph N).AdjHom⟩ x p₂ h₂).symm)⟩
private lemma finite_arrowWalk_length (N : ℕ) : ∀ (n : ℕ) (x y : Config N),
    Finite {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = n}
  | 0, x, y => have := subsingleton_arrowWalk_zero N x y; Finite.of_subsingleton
  | n + 1, x, y => have _ (z : _) := finite_arrowWalk_length N n x z
                   Finite.of_equiv _ (arrowWalkSuccRightEquiv N x y n).symm
/-- Number of zero-length directed walks `W(x, y, 0) = \delta_{x, y}`. -/
@[simp] theorem walkCount_zero (N : ℕ) (x y : Config N) :
    walkCount N x y 0 = if x = y then 1 else 0 := by
  rw [walkCount]; by_cases hxy : x = y
  · subst hxy; have := subsingleton_arrowWalk_zero N x x
    have : Unique {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x x // p.length = 0} :=
      ⟨⟨⟨.nil x, rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩; simp
  · have : IsEmpty {p : TauCeti.ArrowWalk (tasepDigraph N).AdjHom x y // p.length = 0} :=
      ⟨fun ⟨p, hp⟩ ↦ hxy (@Quiver.Path.eq_of_length_zero _ ⟨(tasepDigraph N).AdjHom⟩ x y p hp)⟩
    simp [hxy, Nat.card_of_isEmpty]
/-- Step-from-right recurrence for directed walks of length `n + 1` in `tasepDigraph N`. -/
theorem walkCount_succ_right (N : ℕ) (x y : Config N) (n : ℕ) : walkCount N x y (n + 1) =
    ∑ z : Config N, if (tasepDigraph N).Adj z y then walkCount N x z n else 0 := by
  have _ (z : Config N) := finite_arrowWalk_length N n x z
  rw [walkCount, Nat.card_congr (arrowWalkSuccRightEquiv N x y n), Nat.card_sigma]
  refine sum_congr rfl fun z _ ↦ ?_; rw [Nat.card_prod, ← walkCount_def]
  by_cases hadj : (tasepDigraph N).Adj z y
  · have : Unique ((tasepDigraph N).AdjHom z y) := ⟨⟨⟨hadj⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp only [hadj, ↓reduceIte, Nat.card_unique, mul_one]
  · have : IsEmpty ((tasepDigraph N).AdjHom z y) := ⟨fun e ↦ hadj e.down⟩
    simp only [hadj, ↓reduceIte, Nat.card_of_isEmpty, mul_zero]
private lemma walkCount_eq_adjMatrix_pow (N : ℕ) (n : ℕ) (x y : Config N) : walkCount N x y n =
    ((Matrix.of fun u v : Config N ↦ if (tasepDigraph N).Adj u v then (1 : ℕ) else 0) ^ n) x y := by
  induction n generalizing y with | zero => simp [Matrix.one_apply] | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, walkCount_succ_right]; refine sum_congr rfl fun z _ ↦ ?_
    rw [ih z, Matrix.of_apply]; split_ifs <;> simp
/-- Step-from-left recurrence for directed walks of length `n + 1` in `tasepDigraph N`. -/
theorem walkCount_succ (N : ℕ) (x y : Config N) (n : ℕ) : walkCount N x y (n + 1) =
    ∑ z : Config N, if (tasepDigraph N).Adj x z then walkCount N z y n else 0 := by
  rw [walkCount_eq_adjMatrix_pow, pow_succ', Matrix.mul_apply]; refine sum_congr rfl fun z _ ↦ ?_
  rw [← walkCount_eq_adjMatrix_pow, Matrix.of_apply]; split_ifs <;> simp
/-- Finite-time transition probability matrix `P(t) = \exp(t H_N)` of the homogeneous open TASEP. -/
noncomputable def transitionProbMatrix (N : ℕ) (t : ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ := NormedSpace.exp (t • homTasepGen N)
lemma transitionProbMatrix_def (N : ℕ) (t : ℝ) :
    transitionProbMatrix N t = NormedSpace.exp (t • homTasepGen N) := by rfl
/-- At time `t = 0`, the transition probability matrix is the identity matrix. -/
@[simp] theorem transitionProbMatrix_zero (N : ℕ) : transitionProbMatrix N 0 = 1 := by
  simp [transitionProbMatrix]
/-- Chapman--Kolmogorov semigroup identity `P(s + t) = P(s) P(t)` for `transitionProbMatrix`. -/
theorem transitionProbMatrix_add (N : ℕ) (s t : ℝ) :
    transitionProbMatrix N (s + t) = transitionProbMatrix N s * transitionProbMatrix N t := by
  rw [transitionProbMatrix, transitionProbMatrix, transitionProbMatrix, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl (homTasepGen N)).smul_left s).smul_right t)
/-- Entrywise exponential series convergence for `transitionProbMatrix N t`. -/
theorem hasSum_transitionProbMatrix_apply (N : ℕ) (t : ℝ) (i j : Fin (2 ^ N)) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * (homTasepGen N ^ n) i j)
      (transitionProbMatrix N t i j) := by
  rw [transitionProbMatrix]; convert Matrix.exp_series_hasSum_exp_apply (t • homTasepGen N) i j
    using 1; ext n; rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Rat.smul_def]; push_cast; ring
/-- Entrywise `tsum` formula for `transitionProbMatrix N t`. -/
theorem transitionProbMatrix_apply_eq_tsum (N : ℕ) (t : ℝ) (i j : Fin (2 ^ N)) :
    transitionProbMatrix N t i j =
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * (homTasepGen N ^ n) i j :=
  (hasSum_transitionProbMatrix_apply N t i j).tsum_eq.symm
/-- Word expansion of `H_N^n` over all words `w : Fin n → Fin (N + 1)` of length `n`. -/
theorem homTasepGen_pow_eq_sum_words (N : ℕ) (n : ℕ) : homTasepGen N ^ n =
    ∑ w : Fin n → Fin (N + 1), (List.ofFn fun q ↦ homSiteGen N (w q)).prod := by
  induction n with
  | zero => have : Unique (Fin 0 → Fin (N + 1)) := inferInstance; simp [univ_unique]
  | succ n ih =>
    rw [pow_succ', ih, homTasepGen_def, tasepGen_def, sum_mul]; simp_rw [mul_sum]
    rw [← Fintype.sum_prod_type']; refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin (N + 1))
      _ _ fun p ↦ by simp [List.ofFn_succ, Fin.consEquiv, homSiteGen_def]
end Papers.arxiv_2605_29520
