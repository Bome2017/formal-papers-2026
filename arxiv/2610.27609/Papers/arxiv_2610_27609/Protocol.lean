module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_27609.CompactSharing

/-!
# Small Shares MPC Protocol: Preprocessing, Online Evaluation, and Correctness

Formalization of Section IV of Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, and
Han Mao Kiah, *Big Secrets Small Shares: Revisiting Secure Multi-Party Computation*
(`arXiv:2610.27609v1`, `itw_bsss.tex`, lines 202–265):
- **Section IV.A** (Eqs. 7–8): public scalar multiplication on atomic shares, trailing affine
  gate evaluation, parameter regime (`atomicDeg`, `compactDeg`) and threshold inequalities.
- **Section IV.B** (Eq. 9): Vandermonde preprocessing (`preprocMatrix`, `extractSecret`,
  `extractPoly`, `extractShare`, `extractValidMatchedPairTape`, `assembleCircuitRandomness`),
  invertibility of $m$-column submatrices (`det_preprocSubmatrix_ne_zero`, `preprocSubmatrixEquiv`),
  and batch counts (`numPreprocBatches`, `three_mul_gates_le_numPreprocBatches_mul`).
- **Section IV.C–D**: online 4-step generalized multiplication gate protocol (`multGateStep1U`,
  `multGateStep1V`, `multGateStep3A`, `multGateStep3B`, `multGateStep3W`, `multGateStep4Share`),
  inductive wire correctness (`protocol_wire_sharing_correct`), and end-to-end two-phase circuit
  correctness (`protocol_circuit_correct`, `fullProtocol_circuit_correct`).
-/

namespace Papers.arxiv_2610_27609

open Polynomial Finset
open scoped Matrix

public section

/-! ### 1. Section IV.A — Scalar Multiplication & Parameter Regime (Eqs. 7–8) -/

section ScalarMulCommRing
variable {B : Type*} [CommRing B]

/-- Multiplying an atomic sharing polynomial $f_a(X)$ by $\tilde{s}(X)$ expands as
$\tilde{s}(X)\tilde{a}(X) + X^{2e-1}(\tilde{s}(X) z(X))$ (Section IV.A, lines 206–207). -/
theorem polyRep_mul_atomicPoly (F : Polynomial B) (e : ℕ) (s a : AdjoinRoot F)
    (z : Polynomial B) :
    polyRep F s * atomicPoly F e a z =
      polyRep F s * polyRep F a + Polynomial.X ^ (2 * e - 1) * (polyRep F s * z) := by
  rw [atomicPoly_def]; ring

lemma eval_polyRep_mul_atomicPoly {n : ℕ} (F : Polynomial B) (e : ℕ)
    (α : Fin n → B) (s a : AdjoinRoot F) (z : Polynomial B) (i : Fin n) :
    (polyRep F s * atomicPoly F e a z).eval (α i) =
      (polyRep F s).eval (α i) * atomicShare F e α a z i := by
  rw [Polynomial.eval_mul, atomicShare_apply]

lemma polyRep_mul_atomicPoly_coeff_of_lt (F : Polynomial B) (e : ℕ) (s a : AdjoinRoot F)
    (z : Polynomial B) {k : ℕ} (hk : k < 2 * e - 1) :
    (polyRep F s * atomicPoly F e a z).coeff k = (polyRep F s * polyRep F a).coeff k := by
  rw [polyRep_mul_atomicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hk h).elim, add_zero]

@[simp, grind =] lemma trailingAffineGate_evalRight {F : Polynomial B} {W : Type*}
    (s : AdjoinRoot F) (S : Finset W) (coeff : W → AdjoinRoot F) (val : W → AdjoinRoot F) :
    (trailingAffineGate s S coeff).evalRight val = 1 := by
  rw [GeneralizedMultGate.evalRight_def]
  exact evalAffineComb_empty 1 _ val

/-- Evaluating `trailingAffineGate s S coeff` computes `evalAffineComb s S coeff val`
(Section IV.A, line 212). -/
@[simp, grind =] theorem trailingAffineGate_eval {F : Polynomial B} {W : Type*}
    (s : AdjoinRoot F) (S : Finset W) (coeff : W → AdjoinRoot F) (val : W → AdjoinRoot F) :
    (trailingAffineGate s S coeff).eval val = evalAffineComb s S coeff val := by
  rw [GeneralizedMultGate.eval_def, trailingAffineGate_evalRight, mul_one,
    GeneralizedMultGate.evalLeft_def]
  rfl

end ScalarMulCommRing

section ScalarMulNontrivial
variable {B : Type*} [CommRing B] [Nontrivial B]

theorem polyRep_mul_atomicPoly_natDegree_le {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (s a : AdjoinRoot F) {z : Polynomial B} (hz : z.natDegree ≤ d - (2 * e - 1)) :
    (polyRep F s * atomicPoly F e a z).natDegree ≤ d + e - 1 := by
  refine Polynomial.natDegree_mul_le.trans ?_
  have hs := natDegree_polyRep_le hF hF_deg s
  have ha := atomicPoly_natDegree_le hF hF_deg hd a hz
  omega

theorem polyRep_mul_mem_degreeLT_of_mem_degreeLT {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (s : AdjoinRoot F) {f : Polynomial B} (hf : f ∈ Polynomial.degreeLT B (d + 1)) :
    polyRep F s * f ∈ Polynomial.degreeLT B (d + e) := by
  have hs := degree_polyRep_lt hF hF_deg s
  have hf' : f.degree ≤ (d : ℕ) :=
    Polynomial.mem_degreeLE.mp (by rwa [← Polynomial.degreeLT_succ_eq_degreeLE])
  have hde_eq : (d + e - 1) + 1 = d + e := by omega
  rw [← hde_eq, Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
  have hs' : (polyRep F s).degree ≤ ((e - 1 : ℕ) : WithBot ℕ) := by
    have he_eq : (e - 1) + 1 = e := by omega
    rw [← Polynomial.mem_degreeLE, ← Polynomial.degreeLT_succ_eq_degreeLE, he_eq,
      Polynomial.mem_degreeLT]
    exact hs
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hcast : ((e - 1 : ℕ) : WithBot ℕ) + ((d : ℕ) : WithBot ℕ) =
      ((d + e - 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast (by omega : (e - 1) + d = d + e - 1)
  rw [← hcast]
  exact add_le_add hs' hf'

theorem polyRep_mul_atomicPoly_mem_degreeLT {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (s a : AdjoinRoot F) {z : Polynomial B}
    (hz : z ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    polyRep F s * atomicPoly F e a z ∈ Polynomial.degreeLT B (d + e) :=
  polyRep_mul_mem_degreeLT_of_mem_degreeLT hF hF_deg he s
    (atomicPoly_mem_degreeLT hF hF_deg hd a hz)

@[simp, grind =] theorem decodePoly_polyRep_mul_atomicPoly {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (s a : AdjoinRoot F)
    (z : Polynomial B) :
    decodePoly F e (polyRep F s * atomicPoly F e a z) = s * a := by
  rw [polyRep_mul_atomicPoly, decodePoly_add, decodePoly_X_pow_mul, add_zero,
    decodePoly_of_degree_lt F e (degree_polyRep_mul_lt hF hF_deg he s a), map_mul,
    mk_polyRep hF, mk_polyRep hF]

theorem polyRep_root {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 2 ≤ e) :
    polyRep F (AdjoinRoot.root F) = Polynomial.X := by
  rw [← AdjoinRoot.mk_X]
  refine polyRep_mk_of_degree_lt hF hF_deg ?_
  rw [Polynomial.degree_X]
  exact_mod_cast (by omega : 1 < e)

/-- Witness that public scalar multiplication populates gap degrees $e, \dots, 2e - 2$
(Section IV.A, lines 206–207). -/
theorem scalar_mul_populates_gap_degree {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = 2) (z : Polynomial B) :
    (polyRep F (AdjoinRoot.root F) * atomicPoly F 2 (AdjoinRoot.root F) z).coeff 2 = 1 ∧
      (polyRep F (AdjoinRoot.root F) * atomicPoly F 2 (AdjoinRoot.root F) z).coeff 2 ≠ 0 := by
  have hcoeff :
      (polyRep F (AdjoinRoot.root F) * atomicPoly F 2 (AdjoinRoot.root F) z).coeff 2 = 1 := by
    rw [polyRep_mul_atomicPoly_coeff_of_lt F 2 _ _ z (by decide : 2 < 2 * 2 - 1),
      polyRep_root hF hF_deg (by decide : 2 ≤ 2), ← sq, Polynomial.coeff_X_pow]
    simp
  exact ⟨hcoeff, hcoeff.symm ▸ one_ne_zero⟩

end ScalarMulNontrivial

section ParameterRegime

/-- Atomic sharing degree $d = c + 2e - 2$ (Section IV.A, Eq. 8, ). -/
def atomicDeg (c e : ℕ) : ℕ :=
  c + 2 * e - 2

lemma atomicDeg_def (c e : ℕ) : atomicDeg c e = c + 2 * e - 2 := by rfl

/-- Compact sharing degree $D = 2d = 2(c + 2e - 2)$ (Section IV.A, Eq. 8). -/
def compactDeg (c e : ℕ) : ℕ :=
  2 * atomicDeg c e

lemma compactDeg_def (c e : ℕ) : compactDeg c e = 2 * atomicDeg c e := by rfl

theorem two_mul_sub_one_le_atomicDeg {c e : ℕ} (hc : 1 ≤ c) :
    2 * e - 1 ≤ atomicDeg c e := by
  rw [atomicDeg_def]; omega

@[simp, grind =] theorem atomicDeg_privacy_threshold {c e : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e) :
    atomicDeg c e - (2 * e - 1) + 1 = c := by
  rw [atomicDeg_def]; omega

@[simp, grind =] theorem atomicDeg_sub_two_mul_sub_two {c e : ℕ} (he : 1 ≤ e) :
    atomicDeg c e - (2 * e - 2) = c := by
  rw [atomicDeg_def]; omega

theorem atomicDeg_privacy_threshold_int {c e : ℕ} (he : 1 ≤ e) :
    (atomicDeg c e : ℤ) - 2 * (e : ℤ) + 2 = (c : ℤ) := by
  rw [atomicDeg_def]; omega

theorem compactDeg_reconstruction_threshold {c e : ℕ} (he : 1 ≤ e) :
    compactDeg c e + 1 = 2 * c + 4 * e - 3 := by
  rw [compactDeg_def, atomicDeg_def]; omega

theorem compactDeg_add_one_le_n {c e n : ℕ} (he : 1 ≤ e) (hn : 2 * c + 4 * e - 3 ≤ n) :
    compactDeg c e + 1 ≤ n := by
  rw [compactDeg_reconstruction_threshold he]; exact hn

theorem atomicDeg_add_one_lt_n {c e n : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e)
    (hn : 2 * c + 4 * e - 3 ≤ n) :
    atomicDeg c e + 1 < n := by
  rw [atomicDeg_def]; omega

theorem atomicDeg_add_e_sub_one_le_compactDeg {c e : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e) :
    atomicDeg c e + e - 1 ≤ compactDeg c e := by
  rw [compactDeg_def, atomicDeg_def]; omega

end ParameterRegime

/-! ### 2. Section IV.B — Preprocessing Phase (Eq. 9, ) -/

section PreprocessingCommRing
variable {B : Type*} [CommRing B]

/-- The $m \times n$ Vandermonde preprocessing matrix $M \in B^{m \times n}$ with entries
$M_{k, i} = \alpha_i^k$ (Section IV.B, line 221). -/
def preprocMatrix {n : ℕ} (m : ℕ) (α : Fin n → B) : Matrix (Fin m) (Fin n) B :=
  Matrix.of fun (k : Fin m) (i : Fin n) ↦ (α i) ^ (k : ℕ)

lemma preprocMatrix_def {n : ℕ} (m : ℕ) (α : Fin n → B) :
    preprocMatrix m α = Matrix.of fun (k : Fin m) (i : Fin n) ↦ (α i) ^ (k : ℕ) := by rfl

@[simp, grind =] lemma preprocMatrix_apply {n : ℕ} (m : ℕ) (α : Fin n → B)
    (k : Fin m) (i : Fin n) :
    preprocMatrix m α k i = (α i) ^ (k : ℕ) := by rfl

/-- The $k$-th extracted mask secret $r_k = \sum_{i=1}^n M_{k,i} \sigma_i$ (Section IV.B). -/
noncomputable def extractSecret {n : ℕ} (F : Polynomial B) (m : ℕ) (α : Fin n → B)
    (σ : Fin n → AdjoinRoot F) (k : Fin m) : AdjoinRoot F :=
  ∑ i : Fin n, (preprocMatrix m α k i) • σ i

lemma extractSecret_def {n : ℕ} (F : Polynomial B) (m : ℕ) (α : Fin n → B)
    (σ : Fin n → AdjoinRoot F) (k : Fin m) :
    extractSecret F m α σ k = ∑ i : Fin n, (preprocMatrix m α k i) • σ i := by rfl

/-- The $k$-th extracted polynomial $\sum_{i=1}^n M_{k,i} p_i(X) \in B[X]$ (Section IV.B, Eq. 9). -/
noncomputable def extractPoly {n : ℕ} (m : ℕ) (α : Fin n → B)
    (p : Fin n → Polynomial B) (k : Fin m) : Polynomial B :=
  ∑ i : Fin n, (preprocMatrix m α k i) • p i

lemma extractPoly_def {n : ℕ} (m : ℕ) (α : Fin n → B)
    (p : Fin n → Polynomial B) (k : Fin m) :
    extractPoly m α p k = ∑ i : Fin n, (preprocMatrix m α k i) • p i := by rfl

/-- Local share combination computed by party $P_j$ for the $k$-th extracted sharing in a batch
(Section IV.B, Eq. 9, ). -/
def extractShare {n : ℕ} (m : ℕ) (α : Fin n → B)
    (sh : Fin n → Fin n → B) (k : Fin m) (j : Fin n) : B :=
  ∑ i : Fin n, preprocMatrix m α k i * sh i j

lemma extractShare_def {n : ℕ} (m : ℕ) (α : Fin n → B)
    (sh : Fin n → Fin n → B) (k : Fin m) (j : Fin n) :
    extractShare m α sh k j = ∑ i : Fin n, preprocMatrix m α k i * sh i j := by rfl

@[simp, grind =] lemma polyRep_extractSecret {n : ℕ} (F : Polynomial B) (m : ℕ) (α : Fin n → B)
    (σ : Fin n → AdjoinRoot F) (k : Fin m) :
    polyRep F (extractSecret F m α σ k) = extractPoly m α (fun i ↦ polyRep F (σ i)) k := by
  simp [extractSecret, extractPoly, polyRep_sum, polyRep_smul]

@[simp] lemma eval_extractPoly {n : ℕ} (m : ℕ) (α : Fin n → B)
    (p : Fin n → Polynomial B) (k : Fin m) (j : Fin n) :
    (extractPoly m α p k).eval (α j) = extractShare m α (fun i l ↦ (p i).eval (α l)) k j := by
  change (Polynomial.evalRingHom (α j)) (extractPoly m α p k) = _
  simp [extractPoly, extractShare, map_sum]

@[simp] theorem extractPoly_atomicPoly_eq {n : ℕ} (F : Polynomial B) (e m : ℕ)
    (α : Fin n → B) (σ : Fin n → AdjoinRoot F) (z : Fin n → Polynomial B) (k : Fin m) :
    extractPoly m α (fun i ↦ atomicPoly F e (σ i) (z i)) k =
      atomicPoly F e (extractSecret F m α σ k) (extractPoly m α z k) := by
  simp only [atomicPoly_def, polyRep_extractSecret, extractPoly, Finset.mul_sum,
    ← Finset.sum_add_distrib, smul_add, mul_smul_comm]

@[simp] theorem extractPoly_compactPoly_eq {n : ℕ} (F : Polynomial B) (e m : ℕ)
    (α : Fin n → B) (σ : Fin n → AdjoinRoot F) (ρ Z : Fin n → Polynomial B) (k : Fin m) :
    extractPoly m α (fun i ↦ compactPoly F e (σ i) (ρ i) (Z i)) k =
      compactPoly F e (extractSecret F m α σ k) (extractPoly m α ρ k) (extractPoly m α Z k) := by
  simp only [compactPoly_def, polyRep_extractSecret, extractPoly, Finset.mul_sum,
    ← Finset.sum_add_distrib, smul_add, mul_smul_comm]

@[simp] theorem extractShare_atomicShare_eq {n : ℕ} (F : Polynomial B) (e m : ℕ)
    (α : Fin n → B) (σ : Fin n → AdjoinRoot F) (z : Fin n → Polynomial B)
    (k : Fin m) (j : Fin n) :
    extractShare m α (fun i ↦ atomicShare F e α (σ i) (z i)) k j =
      atomicShare F e α (extractSecret F m α σ k) (extractPoly m α z k) j := by
  rw [atomicShare_apply, ← extractPoly_atomicPoly_eq, eval_extractPoly]
  simp [atomicShare_def]

@[simp] theorem extractShare_compactShare_eq {n : ℕ} (F : Polynomial B) (e m : ℕ)
    (α : Fin n → B) (σ : Fin n → AdjoinRoot F) (ρ Z : Fin n → Polynomial B)
    (k : Fin m) (j : Fin n) :
    extractShare m α (fun i ↦ compactShare F e α (σ i) (ρ i) (Z i)) k j =
      compactShare F e α (extractSecret F m α σ k) (extractPoly m α ρ k)
        (extractPoly m α Z k) j := by
  rw [compactShare_apply, ← extractPoly_compactPoly_eq, eval_extractPoly]
  simp [compactShare_def]

theorem extractPoly_mem_degreeLT {n : ℕ} (m : ℕ) (α : Fin n → B)
    {p : Fin n → Polynomial B} {deg : ℕ}
    (hp : ∀ i : Fin n, p i ∈ Polynomial.degreeLT B deg) (k : Fin m) :
    extractPoly m α p k ∈ Polynomial.degreeLT B deg :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hp i)

/-- The $m \times m$ column submatrix of `preprocMatrix m α` indexed by $\iota : \mathrm{Fin}\; m
\to \mathrm{Fin}\; n$ (Section IV.B, line 226). -/
def preprocSubmatrix {n m : ℕ} (α : Fin n → B) (ι : Fin m → Fin n) :
    Matrix (Fin m) (Fin m) B :=
  Matrix.of fun k l ↦ preprocMatrix m α k (ι l)

lemma preprocSubmatrix_def {n m : ℕ} (α : Fin n → B) (ι : Fin m → Fin n) :
    preprocSubmatrix α ι = Matrix.of fun k l ↦ preprocMatrix m α k (ι l) := by rfl

@[simp, grind =] lemma preprocSubmatrix_apply {n m : ℕ} (α : Fin n → B) (ι : Fin m → Fin n)
    (k l : Fin m) :
    preprocSubmatrix α ι k l = (α (ι l)) ^ (k : ℕ) := by rfl

theorem preprocSubmatrix_eq_transpose_vandermonde {n m : ℕ} (α : Fin n → B)
    (ι : Fin m → Fin n) :
    preprocSubmatrix α ι = (Matrix.vandermonde (α ∘ ι))ᵀ := by
  ext k l
  simp [preprocSubmatrix, Matrix.vandermonde]

theorem det_preprocSubmatrix {n m : ℕ} (α : Fin n → B) (ι : Fin m → Fin n) :
    (preprocSubmatrix α ι).det = (Matrix.vandermonde (α ∘ ι)).det := by
  rw [preprocSubmatrix_eq_transpose_vandermonde, Matrix.det_transpose]

/-- Total number of base-field elements communicated per preprocessing batch: $2n(n-1)$
(Section IV.B, line 226). -/
def preprocBatchCommElements (n : ℕ) : ℕ :=
  2 * n * (n - 1)

lemma preprocBatchCommElements_def (n : ℕ) :
    preprocBatchCommElements n = 2 * n * (n - 1) := by rfl

/-- Total number of preprocessing batches $\lceil 3\mathcal{C} / (n - c) \rceil$
(Section IV.B, line 226). -/
def numPreprocBatches (C n c : ℕ) : ℕ :=
  (3 * C + (n - c) - 1) / (n - c)

lemma numPreprocBatches_def (C n c : ℕ) :
    numPreprocBatches C n c = (3 * C + (n - c) - 1) / (n - c) := by rfl

theorem three_mul_gates_le_numPreprocBatches_mul {C n c : ℕ} (hcn : c < n) :
    3 * C ≤ numPreprocBatches C n c * (n - c) := by
  rw [numPreprocBatches_def]
  rw [Nat.mul_comm ((3 * C + (n - c) - 1) / (n - c)) (n - c)]
  have hm : 0 < n - c := Nat.sub_pos_of_lt hcn
  have hdiv := Nat.div_add_mod (3 * C + (n - c) - 1) (n - c)
  have hmod := Nat.mod_lt (3 * C + (n - c) - 1) hm
  omega

/-- Vandermonde extraction in Section IV.B produces a `MatchedSharingPair` from dealer secrets and
noises. -/
noncomputable def extractMatchedSharingPair {n : ℕ} (F : Polynomial B) (m : ℕ) (α : Fin n → B)
    (σ : Fin n → AdjoinRoot F) (z ρ Z : Fin n → Polynomial B) (k : Fin m) :
    MatchedSharingPair F where
  r := extractSecret F m α σ k
  z := extractPoly m α z k
  ρ := extractPoly m α ρ k
  Z := extractPoly m α Z k

theorem extractMatchedSharingPair_valid {n : ℕ} (F : Polynomial B) (e d m : ℕ) (α : Fin n → B)
    (σ : Fin n → AdjoinRoot F) {z ρ Z : Fin n → Polynomial B}
    (hz : ∀ i, z i ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (hρ : ∀ i, ρ i ∈ Polynomial.degreeLT B (e - 1))
    (hZ : ∀ i, Z i ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) (k : Fin m) :
    (extractMatchedSharingPair F m α σ z ρ Z k).Valid e d :=
  ⟨extractPoly_mem_degreeLT m α hz k,
   extractPoly_mem_degreeLT m α hρ k,
   extractPoly_mem_degreeLT m α hZ k⟩

/-- Vandermonde extraction producing a bounded `ValidMatchedPairTape` directly from a batch of $n$
dealers' `ValidMatchedPairTape`s (Section IV.B, Eq. 9). -/
noncomputable def extractValidMatchedPairTape {n e d : ℕ} (F : Polynomial B) (m : ℕ)
    (α : Fin n → B) (dealers : Fin n → ValidMatchedPairTape F e d) (k : Fin m) :
    ValidMatchedPairTape F e d :=
  (extractSecret F m α (fun i ↦ (dealers i).1) k,
   ⟨extractPoly m α (fun i ↦ (dealers i).2.1.1) k,
    extractPoly_mem_degreeLT m α (fun i ↦ (dealers i).2.1.2) k⟩,
   ⟨extractPoly m α (fun i ↦ (dealers i).2.2.1.1) k,
    extractPoly_mem_degreeLT m α (fun i ↦ (dealers i).2.2.1.2) k⟩,
   ⟨extractPoly m α (fun i ↦ (dealers i).2.2.2.1) k,
    extractPoly_mem_degreeLT m α (fun i ↦ (dealers i).2.2.2.2) k⟩)

lemma extractValidMatchedPairTape_toPair {n e d : ℕ} (F : Polynomial B) (m : ℕ)
    (α : Fin n → B) (dealers : Fin n → ValidMatchedPairTape F e d) (k : Fin m) :
    (extractValidMatchedPairTape F m α dealers k).toPair =
      extractMatchedSharingPair F m α (fun i ↦ (dealers i).1)
        (fun i ↦ (dealers i).2.1.1) (fun i ↦ (dealers i).2.2.1.1)
        (fun i ↦ (dealers i).2.2.2.1) k := by
  rfl

/-- `extractValidMatchedPairTape` is the $B$-linear combination
$\sum_i M_{k,i} \cdot \mathrm{dealers}_i$ on `ValidMatchedPairTape F e d`. -/
lemma extractValidMatchedPairTape_eq_sum {n e d m : ℕ} (F : Polynomial B) (α : Fin n → B)
    (dealers : Fin n → ValidMatchedPairTape F e d) (k : Fin m) :
    extractValidMatchedPairTape F m α dealers k =
      ∑ i : Fin n, (preprocMatrix m α k i) • dealers i := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [extractValidMatchedPairTape, extractSecret_def, Prod.fst_sum]
  · apply Subtype.ext
    simp [extractValidMatchedPairTape, extractPoly_def, Prod.snd_sum, Prod.fst_sum]
  · apply Subtype.ext
    simp [extractValidMatchedPairTape, extractPoly_def, Prod.snd_sum, Prod.fst_sum]
  · apply Subtype.ext
    simp [extractValidMatchedPairTape, extractPoly_def, Prod.snd_sum]

/-- Assemble the full online `CircuitRandomness` by extracting $3\mathcal{C}$ matched pairs from
the $b$ preprocessing batches (`preproc : PreprocTape F e d n b`, $b \cdot m \ge 3\mathcal{C}$)
and combining them with the online phase noises (`online : OnlineTape B e d ℓ_I C`). -/
noncomputable def assembleCircuitRandomness {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) :
    CircuitRandomness F ℓ_I C :=
  let getPair (idx : ℕ) (hidx : idx < 3 * C) : MatchedSharingPair F :=
    let r : Fin b := ⟨idx / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le hidx hcap)⟩
    let k : Fin m := ⟨idx % m, Nat.mod_lt idx hm⟩
    (extractValidMatchedPairTape F m α (preproc r) k).toPair
  { inputNoise := fun i ↦ (online.1 i).1
    gateRand := fun g ↦
      { pair₁ := getPair (3 * g.1) (by omega)
        pair₂ := getPair (3 * g.1 + 1) (by omega)
        pair₃ := getPair (3 * g.1 + 2) (by omega)
        zU := (online.2 g).1.1
        zV := (online.2 g).2.1.1
        zW := (online.2 g).2.2.1 } }

@[simp] lemma assembleCircuitRandomness_inputNoise {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (i : Fin ℓ_I) :
    (assembleCircuitRandomness F α hm hcap preproc online).inputNoise i = (online.1 i).1 := by
  rfl

@[simp] lemma assembleCircuitRandomness_pair₁ {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).pair₁ =
      (extractValidMatchedPairTape F m α
        (preproc ⟨(3 * g.1) / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩)
        ⟨(3 * g.1) % m, Nat.mod_lt _ hm⟩).toPair := by
  rfl

@[simp] lemma assembleCircuitRandomness_pair₂ {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).pair₂ =
      (extractValidMatchedPairTape F m α
        (preproc ⟨(3 * g.1 + 1) / m,
          (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩)
        ⟨(3 * g.1 + 1) % m, Nat.mod_lt _ hm⟩).toPair := by
  rfl

@[simp] lemma assembleCircuitRandomness_pair₃ {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).pair₃ =
      (extractValidMatchedPairTape F m α
        (preproc ⟨(3 * g.1 + 2) / m,
          (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩)
        ⟨(3 * g.1 + 2) % m, Nat.mod_lt _ hm⟩).toPair := by
  rfl

@[simp] lemma assembleCircuitRandomness_zU {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).zU =
      (online.2 g).1.1 := by
  rfl

@[simp] lemma assembleCircuitRandomness_zV {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).zV =
      (online.2 g).2.1.1 := by
  rfl

@[simp] lemma assembleCircuitRandomness_zW {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    ((assembleCircuitRandomness F α hm hcap preproc online).gateRand g).zW =
      (online.2 g).2.2.1 := by
  rfl

theorem assembleCircuitRandomness_valid {n e d b m ℓ_I C : ℕ} (F : Polynomial B)
    (α : Fin n → B) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) :
    (assembleCircuitRandomness F α hm hcap preproc online).Valid e d := by
  refine ⟨fun i ↦ (online.1 i).2, fun g ↦ ?_⟩
  refine ⟨ValidMatchedPairTape.toPair_valid _, ValidMatchedPairTape.toPair_valid _,
    ValidMatchedPairTape.toPair_valid _, (online.2 g).1.2, (online.2 g).2.1.2,
    (online.2 g).2.2.2⟩

end PreprocessingCommRing

section PreprocessingField
variable {B : Type*} [Field B]

theorem det_preprocSubmatrix_ne_zero {n m : ℕ} {α : Fin n → B} (hα : Function.Injective α)
    {ι : Fin m → Fin n} (hι : Function.Injective ι) :
    (preprocSubmatrix α ι).det ≠ 0 := by
  rw [det_preprocSubmatrix, Matrix.det_vandermonde_ne_zero_iff]
  exact hα.comp hι

/-- The invertible $m \times m$ linear equivalence given by any $m$ columns of the Vandermonde
preprocessing matrix $M$. -/
noncomputable def preprocSubmatrixEquiv {n m : ℕ} {α : Fin n → B} (hα : Function.Injective α)
    {ι : Fin m → Fin n} (hι : Function.Injective ι) :
    (Fin m → B) ≃ₗ[B] (Fin m → B) where
  toFun v := preprocSubmatrix α ι *ᵥ v
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _
  invFun w := (preprocSubmatrix α ι)⁻¹ *ᵥ w
  left_inv v := by
    dsimp
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (det_preprocSubmatrix_ne_zero hα hι)),
      Matrix.one_mulVec]
  right_inv w := by
    dsimp
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (det_preprocSubmatrix_ne_zero hα hι)),
      Matrix.one_mulVec]

@[simp, grind =] lemma preprocSubmatrixEquiv_apply {n m : ℕ} {α : Fin n → B}
    (hα : Function.Injective α) {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (v : Fin m → B) :
    preprocSubmatrixEquiv hα hι v = preprocSubmatrix α ι *ᵥ v := by rfl

@[simp, grind =] lemma preprocSubmatrixEquiv_symm_apply {n m : ℕ} {α : Fin n → B}
    (hα : Function.Injective α) {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (w : Fin m → B) :
    (preprocSubmatrixEquiv hα hι).symm w = (preprocSubmatrix α ι)⁻¹ *ᵥ w := by rfl

end PreprocessingField

/-! ### 3. Section IV.C & IV.D — Online Evaluation & Full Two-Phase Correctness -/

section UnmaskedAffinePolyCommRing
variable {B : Type*} [CommRing B]

/-- The unmasked affine combination polynomial
$\tilde{s}(X) + \sum_{j \in S} \tilde{s}_j(X) f_j(X) \in B[X]$ (Section IV.D, line 258). -/
noncomputable def unmaskedAffinePoly {W : Type*} (F : Polynomial B) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) (f : W → Polynomial B) : Polynomial B :=
  polyRep F s + ∑ j ∈ S, polyRep F (s_coeff j) * f j

lemma unmaskedAffinePoly_def {W : Type*} (F : Polynomial B) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) (f : W → Polynomial B) :
    unmaskedAffinePoly F s S s_coeff f =
      polyRep F s + ∑ j ∈ S, polyRep F (s_coeff j) * f j := by rfl

@[simp, grind =] theorem eval_unmaskedAffinePoly {W : Type*} (F : Polynomial B) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) (f : W → Polynomial B) (x : B) :
    (unmaskedAffinePoly F s S s_coeff f).eval x =
      (polyRep F s).eval x + ∑ j ∈ S, (polyRep F (s_coeff j)).eval x * (f j).eval x := by
  simp only [unmaskedAffinePoly, ← Polynomial.coe_evalRingHom, map_add, map_sum, map_mul]

theorem unmaskedAffinePoly_mod_X_pow {W : Type*} (F : Polynomial B) (e : ℕ) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) (a : W → AdjoinRoot F)
    (z : W → Polynomial B) :
    unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z j)) %ₘ
        Polynomial.X ^ (2 * e - 1) =
      (polyRep F s + ∑ j ∈ S, polyRep F (s_coeff j) * polyRep F (a j)) %ₘ
        Polynomial.X ^ (2 * e - 1) := by
  have hdecomp :
      unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z j)) =
        (polyRep F s + ∑ j ∈ S, polyRep F (s_coeff j) * polyRep F (a j)) +
          Polynomial.X ^ (2 * e - 1) * ∑ j ∈ S, polyRep F (s_coeff j) * z j := by
    simp only [unmaskedAffinePoly, polyRep_mul_atomicPoly, Finset.sum_add_distrib,
      Finset.mul_sum, add_assoc]
  rw [hdecomp, Polynomial.add_modByMonic,
    Polynomial.self_mul_modByMonic (Polynomial.monic_X_pow (2 * e - 1)), add_zero]

end UnmaskedAffinePolyCommRing

section UnmaskedAffinePolyNontrivial
variable {B : Type*} [CommRing B] [Nontrivial B]

theorem unmaskedAffinePoly_mem_degreeLT_add_e {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) {f : W → Polynomial B}
    (hf : ∀ j ∈ S, f j ∈ Polynomial.degreeLT B (d + 1)) :
    unmaskedAffinePoly F s S s_coeff f ∈ Polynomial.degreeLT B (d + e) := by
  refine Submodule.add_mem _
    (Polynomial.degreeLT_mono (by omega) (polyRep_mem_degreeLT hF hF_deg s)) ?_
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  exact polyRep_mul_mem_degreeLT_of_mem_degreeLT hF hF_deg he (s_coeff j) (hf j hj)

theorem unmaskedAffinePoly_mem_degreeLT {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F) {f : W → Polynomial B}
    (hf : ∀ j ∈ S, f j ∈ Polynomial.degreeLT B (d + 1)) :
    unmaskedAffinePoly F s S s_coeff f ∈ Polynomial.degreeLT B (2 * d + 1) :=
  Polynomial.degreeLT_mono (by omega : d + e ≤ 2 * d + 1)
    (unmaskedAffinePoly_mem_degreeLT_add_e hF hF_deg he s S s_coeff hf)

@[simp] theorem decodePoly_unmaskedAffinePoly {W : Type*} {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (s : AdjoinRoot F)
    (S : Finset W) (s_coeff : W → AdjoinRoot F) (a : W → AdjoinRoot F)
    (z : W → Polynomial B) :
    decodePoly F e (unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z j))) =
      evalAffineComb s S s_coeff a := by
  rw [unmaskedAffinePoly_def, evalAffineComb_def]
  rw [decodePoly_add, decodePoly_of_degree_lt F e
    ((degree_polyRep_lt hF hF_deg s).trans_le (by exact_mod_cast (by omega : e ≤ 2 * e - 1))),
    mk_polyRep hF, ← decodePolyLinearMap_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decodePolyLinearMap_apply, decodePoly_polyRep_mul_atomicPoly hF hF_deg he]

end UnmaskedAffinePolyNontrivial

section OnlineProtocolSteps
variable {B : Type*} [Field B]

/-- Input/output gate atomic reconstruction over all $n$ parties when $d + 1 \le n$. -/
theorem inputGate_reconstruct_univ {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (x : AdjoinRoot F) {z_x : Polynomial B}
    (hzx : z_x ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    reconstructAtomic F e Finset.univ α (atomicShare F e α x z_x) = x := by
  refine reconstructAtomic_eq hF hF_deg he hd ?_ hα.injOn x hzx
  simpa using hn

/-- Step 1 left message $u_i$ sent by party $P_i$ to $P_{\mathsf{king}}$
(Section IV.C, line 239). -/
noncomputable def multGateStep1U {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F)
    (a_sh : W → Fin n → B) (r₁ : AdjoinRoot F) (ρ₁ Z₁ : Polynomial B) (i : Fin n) : B :=
  compactShare F e α r₁ ρ₁ Z₁ i + (polyRep F s).eval (α i) +
    ∑ j ∈ S, (polyRep F (s_coeff j)).eval (α i) * a_sh j i

lemma multGateStep1U_def {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F)
    (a_sh : W → Fin n → B) (r₁ : AdjoinRoot F) (ρ₁ Z₁ : Polynomial B) (i : Fin n) :
    multGateStep1U F e α s S s_coeff a_sh r₁ ρ₁ Z₁ i =
      compactShare F e α r₁ ρ₁ Z₁ i + (polyRep F s).eval (α i) +
        ∑ j ∈ S, (polyRep F (s_coeff j)).eval (α i) * a_sh j i := by rfl

/-- Step 1 right message $v_i$ sent by party $P_i$ to $P_{\mathsf{king}}$
(Section IV.C, line 240). -/
noncomputable def multGateStep1V {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (t : AdjoinRoot F) (R : Finset W) (t_coeff : W → AdjoinRoot F)
    (b_sh : W → Fin n → B) (r₂ : AdjoinRoot F) (ρ₂ Z₂ : Polynomial B) (i : Fin n) : B :=
  compactShare F e α r₂ ρ₂ Z₂ i + (polyRep F t).eval (α i) +
    ∑ k ∈ R, (polyRep F (t_coeff k)).eval (α i) * b_sh k i

lemma multGateStep1V_def {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (t : AdjoinRoot F) (R : Finset W) (t_coeff : W → AdjoinRoot F)
    (b_sh : W → Fin n → B) (r₂ : AdjoinRoot F) (ρ₂ Z₂ : Polynomial B) (i : Fin n) :
    multGateStep1V F e α t R t_coeff b_sh r₂ ρ₂ Z₂ i =
      compactShare F e α r₂ ρ₂ Z₂ i + (polyRep F t).eval (α i) +
        ∑ k ∈ R, (polyRep F (t_coeff k)).eval (α i) * b_sh k i := by rfl

@[simp] lemma multGateStep1U_eq_eval {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ)
    (α : Fin n → B) (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F)
    (a : W → AdjoinRoot F) (z_a : W → Polynomial B)
    (r₁ : AdjoinRoot F) (ρ₁ Z₁ : Polynomial B) (i : Fin n) :
    multGateStep1U F e α s S s_coeff (fun j ↦ atomicShare F e α (a j) (z_a j)) r₁ ρ₁ Z₁ i =
      (compactPoly F e r₁ ρ₁ Z₁ +
        unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z_a j))).eval (α i) := by
  simp [multGateStep1U, add_assoc]

@[simp] lemma multGateStep1V_eq_eval {n : ℕ} {W : Type*} (F : Polynomial B) (e : ℕ)
    (α : Fin n → B) (t : AdjoinRoot F) (R : Finset W) (t_coeff : W → AdjoinRoot F)
    (b : W → AdjoinRoot F) (z_b : W → Polynomial B)
    (r₂ : AdjoinRoot F) (ρ₂ Z₂ : Polynomial B) (i : Fin n) :
    multGateStep1V F e α t R t_coeff (fun k ↦ atomicShare F e α (b k) (z_b k)) r₂ ρ₂ Z₂ i =
      (compactPoly F e r₂ ρ₂ Z₂ +
        unmaskedAffinePoly F t R t_coeff (fun k ↦ atomicPoly F e (b k) (z_b k))).eval (α i) := by
  simp [multGateStep1V, add_assoc]

theorem multGate_step2_interpolate_U {n : ℕ} {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F)
    (a : W → AdjoinRoot F) {z_a : W → Polynomial B}
    (hza : ∀ j ∈ S, z_a j ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r₁ : AdjoinRoot F) {ρ₁ Z₁ : Polynomial B}
    (hρ₁ : ρ₁ ∈ Polynomial.degreeLT B (e - 1))
    (hZ₁ : Z₁ ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    Lagrange.interpolate Finset.univ α
      (multGateStep1U F e α s S s_coeff (fun j ↦ atomicShare F e α (a j) (z_a j)) r₁ ρ₁ Z₁) =
      compactPoly F e r₁ ρ₁ Z₁ +
        unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z_a j)) := by
  symm
  have hmem :
      compactPoly F e r₁ ρ₁ Z₁ +
        unmaskedAffinePoly F s S s_coeff (fun j ↦ atomicPoly F e (a j) (z_a j)) ∈
        Polynomial.degreeLT B (2 * d + 1) := by
    refine Submodule.add_mem _ (compactPoly_mem_degreeLT hF hF_deg he (by omega) r₁ hρ₁ hZ₁) ?_
    refine unmaskedAffinePoly_mem_degreeLT hF hF_deg he hd s S s_coeff fun j hj ↦ ?_
    exact atomicPoly_mem_degreeLT hF hF_deg hd (a j) (hza j hj)
  have hinj : Set.InjOn α (Finset.univ : Finset (Fin n)) := hα.injOn
  refine (Lagrange.eq_interpolate hinj ?_).trans ?_
  · refine (Polynomial.mem_degreeLT.mp hmem).trans_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hn
  · refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
    exact (multGateStep1U_eq_eval F e α s S s_coeff a z_a r₁ ρ₁ Z₁ i).symm

theorem multGate_step2_interpolate_V {n : ℕ} {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (t : AdjoinRoot F) (R : Finset W) (t_coeff : W → AdjoinRoot F)
    (b : W → AdjoinRoot F) {z_b : W → Polynomial B}
    (hzb : ∀ k ∈ R, z_b k ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r₂ : AdjoinRoot F) {ρ₂ Z₂ : Polynomial B}
    (hρ₂ : ρ₂ ∈ Polynomial.degreeLT B (e - 1))
    (hZ₂ : Z₂ ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    Lagrange.interpolate Finset.univ α
      (multGateStep1V F e α t R t_coeff (fun k ↦ atomicShare F e α (b k) (z_b k)) r₂ ρ₂ Z₂) =
      compactPoly F e r₂ ρ₂ Z₂ +
        unmaskedAffinePoly F t R t_coeff (fun k ↦ atomicPoly F e (b k) (z_b k)) :=
  multGate_step2_interpolate_U hF hF_deg he hd hn hα t R t_coeff b hzb r₂ hρ₂ hZ₂

theorem multGate_step2_recover_U {n : ℕ} {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (s : AdjoinRoot F) (S : Finset W) (s_coeff : W → AdjoinRoot F)
    (a : W → AdjoinRoot F) {z_a : W → Polynomial B}
    (hza : ∀ j ∈ S, z_a j ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r₁ : AdjoinRoot F) {ρ₁ Z₁ : Polynomial B}
    (hρ₁ : ρ₁ ∈ Polynomial.degreeLT B (e - 1))
    (hZ₁ : Z₁ ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    reconstructCompact F e Finset.univ α
      (multGateStep1U F e α s S s_coeff (fun j ↦ atomicShare F e α (a j) (z_a j)) r₁ ρ₁ Z₁) =
      evalAffineComb s S s_coeff a + r₁ := by
  rw [reconstructCompact_def,
    multGate_step2_interpolate_U hF hF_deg he hd hn hα s S s_coeff a hza r₁ hρ₁ hZ₁,
    decodePoly_add, decodePoly_compactPoly hF hF_deg he r₁ hρ₁ Z₁,
    decodePoly_unmaskedAffinePoly hF hF_deg he s S s_coeff a z_a, add_comm]

theorem multGate_step2_recover_V {n : ℕ} {W : Type*} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (t : AdjoinRoot F) (R : Finset W) (t_coeff : W → AdjoinRoot F)
    (b : W → AdjoinRoot F) {z_b : W → Polynomial B}
    (hzb : ∀ k ∈ R, z_b k ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r₂ : AdjoinRoot F) {ρ₂ Z₂ : Polynomial B}
    (hρ₂ : ρ₂ ∈ Polynomial.degreeLT B (e - 1))
    (hZ₂ : Z₂ ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    reconstructCompact F e Finset.univ α
      (multGateStep1V F e α t R t_coeff (fun k ↦ atomicShare F e α (b k) (z_b k)) r₂ ρ₂ Z₂) =
      evalAffineComb t R t_coeff b + r₂ :=
  multGate_step2_recover_U hF hF_deg he hd hn hα t R t_coeff b hzb r₂ hρ₂ hZ₂

/-- Step 3 local unmasking of $A$: $a'_i = [U; d]_i - [r_1; d]_i$ (Section IV.C, line 246). -/
noncomputable def multGateStep3A {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (U : AdjoinRoot F) (z_U : Polynomial B) (r₁ : AdjoinRoot F) (z_r₁ : Polynomial B)
    (i : Fin n) : B :=
  atomicShare F e α U z_U i - atomicShare F e α r₁ z_r₁ i

lemma multGateStep3A_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (U : AdjoinRoot F) (z_U : Polynomial B) (r₁ : AdjoinRoot F) (z_r₁ : Polynomial B)
    (i : Fin n) :
    multGateStep3A F e α U z_U r₁ z_r₁ i =
      atomicShare F e α U z_U i - atomicShare F e α r₁ z_r₁ i := by rfl

/-- Step 3 local unmasking of $B$: $b'_i = [V; d]_i - [r_2; d]_i$ (Section IV.C, line 246). -/
noncomputable def multGateStep3B {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (V : AdjoinRoot F) (z_V : Polynomial B) (r₂ : AdjoinRoot F) (z_r₂ : Polynomial B)
    (i : Fin n) : B :=
  atomicShare F e α V z_V i - atomicShare F e α r₂ z_r₂ i

lemma multGateStep3B_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (V : AdjoinRoot F) (z_V : Polynomial B) (r₂ : AdjoinRoot F) (z_r₂ : Polynomial B)
    (i : Fin n) :
    multGateStep3B F e α V z_V r₂ z_r₂ i =
      atomicShare F e α V z_V i - atomicShare F e α r₂ z_r₂ i := by rfl

/-- Step 3 masked product message $w_i = a'_i b'_i + \langle r_3; 2d \rangle_i$
(Section IV.C, line 247). -/
noncomputable def multGateStep3W {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (U : AdjoinRoot F) (z_U : Polynomial B) (r₁ : AdjoinRoot F) (z_r₁ : Polynomial B)
    (V : AdjoinRoot F) (z_V : Polynomial B) (r₂ : AdjoinRoot F) (z_r₂ : Polynomial B)
    (r₃ : AdjoinRoot F) (ρ₃ Z₃ : Polynomial B) (i : Fin n) : B :=
  multGateStep3A F e α U z_U r₁ z_r₁ i * multGateStep3B F e α V z_V r₂ z_r₂ i +
    compactShare F e α r₃ ρ₃ Z₃ i

lemma multGateStep3W_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (U : AdjoinRoot F) (z_U : Polynomial B) (r₁ : AdjoinRoot F) (z_r₁ : Polynomial B)
    (V : AdjoinRoot F) (z_V : Polynomial B) (r₂ : AdjoinRoot F) (z_r₂ : Polynomial B)
    (r₃ : AdjoinRoot F) (ρ₃ Z₃ : Polynomial B) (i : Fin n) :
    multGateStep3W F e α U z_U r₁ z_r₁ V z_V r₂ z_r₂ r₃ ρ₃ Z₃ i =
      multGateStep3A F e α U z_U r₁ z_r₁ i * multGateStep3B F e α V z_V r₂ z_r₂ i +
        compactShare F e α r₃ ρ₃ Z₃ i := by rfl

@[simp, grind =] theorem multGate_step3_unmask_A {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (A r₁ : AdjoinRoot F) (z_U z_r₁ : Polynomial B) (i : Fin n) :
    multGateStep3A F e α (A + r₁) z_U r₁ z_r₁ i =
      atomicShare F e α A (z_U - z_r₁) i := by
  rw [multGateStep3A, ← atomicShare_sub, add_sub_cancel_right]

@[simp, grind =] theorem multGate_step3_unmask_B {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (B_val r₂ : AdjoinRoot F) (z_V z_r₂ : Polynomial B) (i : Fin n) :
    multGateStep3B F e α (B_val + r₂) z_V r₂ z_r₂ i =
      atomicShare F e α B_val (z_V - z_r₂) i := by
  rw [multGateStep3B, ← atomicShare_sub, add_sub_cancel_right]

@[simp, grind =] lemma multGateStep3W_eq_basicMultStep1Msg {n : ℕ} (F : Polynomial B) (e : ℕ)
    (α : Fin n → B) (A r₁ : AdjoinRoot F) (z_U z_r₁ : Polynomial B)
    (B_val r₂ : AdjoinRoot F) (z_V z_r₂ : Polynomial B)
    (r₃ : AdjoinRoot F) (ρ₃ Z₃ : Polynomial B) :
    multGateStep3W F e α (A + r₁) z_U r₁ z_r₁ (B_val + r₂) z_V r₂ z_r₂ r₃ ρ₃ Z₃ =
      basicMultStep1Msg F e α A (z_U - z_r₁) B_val (z_V - z_r₂) r₃ ρ₃ Z₃ := by
  ext i
  simp [multGateStep3W]

theorem multGate_step4_recover_W {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (A r₁ : AdjoinRoot F) {z_U z_r₁ : Polynomial B}
    (hzU : z_U ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (hzr₁ : z_r₁ ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (B_val r₂ : AdjoinRoot F) {z_V z_r₂ : Polynomial B}
    (hzV : z_V ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (hzr₂ : z_r₂ ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r₃ : AdjoinRoot F) {ρ₃ Z₃ : Polynomial B}
    (hρ₃ : ρ₃ ∈ Polynomial.degreeLT B (e - 1))
    (hZ₃ : Z₃ ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    reconstructCompact F e Finset.univ α
      (multGateStep3W F e α (A + r₁) z_U r₁ z_r₁ (B_val + r₂) z_V r₂ z_r₂ r₃ ρ₃ Z₃) =
      A * B_val + r₃ := by
  rw [multGateStep3W_eq_basicMultStep1Msg]
  refine basicMult_step2_king_recovers hF hF_deg he hd ?_ hα.injOn
    A (Submodule.sub_mem _ hzU hzr₁) B_val (Submodule.sub_mem _ hzV hzr₂) r₃ hρ₃ hZ₃
  simpa using hn

/-- Step 4 final local unmasking: $[A B; d]_i = [W; d]_i - [r_3; d]_i$ (Section IV.C, line 250). -/
noncomputable def multGateStep4Share {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (W_val : AdjoinRoot F) (z_W : Polynomial B) (r₃ : AdjoinRoot F) (z_r₃ : Polynomial B)
    (i : Fin n) : B :=
  atomicShare F e α W_val z_W i - atomicShare F e α r₃ z_r₃ i

lemma multGateStep4Share_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (W_val : AdjoinRoot F) (z_W : Polynomial B) (r₃ : AdjoinRoot F) (z_r₃ : Polynomial B)
    (i : Fin n) :
    multGateStep4Share F e α W_val z_W r₃ z_r₃ i =
      atomicShare F e α W_val z_W i - atomicShare F e α r₃ z_r₃ i := by rfl

@[simp, grind =] theorem multGate_step4_correct {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (A B_val r₃ : AdjoinRoot F) (z_W z_r₃ : Polynomial B) (i : Fin n) :
    multGateStep4Share F e α (A * B_val + r₃) z_W r₃ z_r₃ i =
      atomicShare F e α (A * B_val) (z_W - z_r₃) i := by
  rw [multGateStep4Share, ← atomicShare_sub, add_sub_cancel_right]

end OnlineProtocolSteps

section FullCircuitProtocol
variable {B : Type*} [Field B]

/-- Resulting $d$-atomic noise polynomial on wire `w : Fin (ℓ_I + C)` after online evaluation. -/
noncomputable def protocolWireNoise {F : Polynomial B} {ℓ_I C : ℕ}
    (rand : CircuitRandomness F ℓ_I C) (w : Fin (ℓ_I + C)) : Polynomial B :=
  if h : w.1 < ℓ_I then
    rand.inputNoise ⟨w.1, h⟩
  else
    let m : Fin C := ⟨w.1 - ℓ_I, by omega⟩
    (rand.gateRand m).zW - (rand.gateRand m).pair₃.z

@[simp] lemma protocolWireNoise_of_lt {F : Polynomial B} {ℓ_I C : ℕ}
    (rand : CircuitRandomness F ℓ_I C) (w : Fin (ℓ_I + C)) (h : w.1 < ℓ_I) :
    protocolWireNoise rand w = rand.inputNoise ⟨w.1, h⟩ := by
  rw [protocolWireNoise]; simp [h]

lemma protocolWireNoise_of_ge {F : Polynomial B} {ℓ_I C : ℕ}
    (rand : CircuitRandomness F ℓ_I C) (w : Fin (ℓ_I + C)) (h : ¬ w.1 < ℓ_I) :
    protocolWireNoise rand w =
      (rand.gateRand ⟨w.1 - ℓ_I, by omega⟩).zW -
        (rand.gateRand ⟨w.1 - ℓ_I, by omega⟩).pair₃.z := by
  rw [protocolWireNoise]; simp [h]

theorem protocolWireNoise_mem_degreeLT {F : Polynomial B} {e d ℓ_I C : ℕ}
    {rand : CircuitRandomness F ℓ_I C} (hrand : rand.Valid e d) (w : Fin (ℓ_I + C)) :
    protocolWireNoise rand w ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) := by
  rw [protocolWireNoise]
  split_ifs with h
  · exact hrand.1 ⟨w.1, h⟩
  · have hgr := hrand.2 ⟨w.1 - ℓ_I, by omega⟩
    exact Submodule.sub_mem _ hgr.2.2.2.2.2 hgr.2.2.1.1

/-- Online protocol share vector held by the $n$ parties at wire `w : Fin (ℓ_I + C)` during
gate-by-gate execution (Section IV.C). -/
noncomputable def protocolWireShare {n : ℕ} {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (e : ℕ) (α : Fin n → B)
    (rand : CircuitRandomness F ℓ_I C) (inputs : Fin ℓ_I → AdjoinRoot F)
    (w : Fin (ℓ_I + C)) : Fin n → B :=
  if h : w.1 < ℓ_I then
    atomicShare F e α (inputs ⟨w.1, h⟩) (rand.inputNoise ⟨w.1, h⟩)
  else
    let g := ckt.gate ⟨w.1 - ℓ_I, by omega⟩
    let gr := rand.gateRand ⟨w.1 - ℓ_I, by omega⟩
    let prevShares : Fin (ℓ_I + (w.1 - ℓ_I)) → Fin n → B := fun u ↦
      protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩
    let uMsg := multGateStep1U F e α g.s g.S g.sCoeff prevShares
      gr.pair₁.r gr.pair₁.ρ gr.pair₁.Z
    let vMsg := multGateStep1V F e α g.t g.R g.tCoeff prevShares
      gr.pair₂.r gr.pair₂.ρ gr.pair₂.Z
    let U := reconstructCompact F e Finset.univ α uMsg
    let V := reconstructCompact F e Finset.univ α vMsg
    let wMsg := multGateStep3W F e α U gr.zU gr.pair₁.r gr.pair₁.z
      V gr.zV gr.pair₂.r gr.pair₂.z gr.pair₃.r gr.pair₃.ρ gr.pair₃.Z
    let W_val := reconstructCompact F e Finset.univ α wMsg
    multGateStep4Share F e α W_val gr.zW gr.pair₃.r gr.pair₃.z
termination_by w.1
decreasing_by
  have hu : u.1 < ℓ_I + (w.1 - ℓ_I) := u.2
  omega

/-- Online protocol output value reconstructed by $P_{\mathsf{king}}$ at output gate `o : Fin ℓ_O`
(Section IV.C, line 255). -/
noncomputable def protocolEvalOutput {n : ℕ} {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (e : ℕ) (α : Fin n → B)
    (rand : CircuitRandomness F ℓ_I C) (inputs : Fin ℓ_I → AdjoinRoot F)
    (o : Fin ℓ_O) : AdjoinRoot F :=
  reconstructAtomic F e Finset.univ α (protocolWireShare ckt e α rand inputs (ckt.outputWire o))

lemma protocolEvalOutput_def {n : ℕ} {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (e : ℕ) (α : Fin n → B)
    (rand : CircuitRandomness F ℓ_I C) (inputs : Fin ℓ_I → AdjoinRoot F)
    (o : Fin ℓ_O) :
    protocolEvalOutput ckt e α rand inputs o =
      reconstructAtomic F e Finset.univ α
        (protocolWireShare ckt e α rand inputs (ckt.outputWire o)) := by rfl

/-- End-to-end two-phase protocol output from a `FullProtocolTape` (preprocessing + online). -/
noncomputable def fullProtocolEvalOutput {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (α : Fin n → B) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (tape : FullProtocolTape F e d n b ℓ_I C)
    (inputs : Fin ℓ_I → AdjoinRoot F) (o : Fin ℓ_O) : AdjoinRoot F :=
  protocolEvalOutput ckt e α (assembleCircuitRandomness F α hm hcap tape.1 tape.2) inputs o

lemma fullProtocolEvalOutput_def {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (α : Fin n → B) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (tape : FullProtocolTape F e d n b ℓ_I C)
    (inputs : Fin ℓ_I → AdjoinRoot F) (o : Fin ℓ_O) :
    fullProtocolEvalOutput ckt α hm hcap tape inputs o =
      protocolEvalOutput ckt e α
        (assembleCircuitRandomness F α hm hcap tape.1 tape.2) inputs o := by
  rfl

/-- **Inductive Wire Correctness of the Online MPC Protocol** (Section IV.D, lines 257–265). -/
theorem protocol_wire_sharing_correct {n : ℕ} {F : Polynomial B} {e d ℓ_I C ℓ_O : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O)
    {rand : CircuitRandomness F ℓ_I C} (hrand : rand.Valid e d)
    (inputs : Fin ℓ_I → AdjoinRoot F) (w : Fin (ℓ_I + C)) :
    protocolWireShare ckt e α rand inputs w =
      atomicShare F e α (ckt.evalWire inputs w) (protocolWireNoise rand w) := by
  induction hw : w.1 using Nat.strongRecOn generalizing w with
  | ind k ih =>
    subst hw
    conv_lhs => rw [protocolWireShare]
    by_cases hlt : w.1 < ℓ_I
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      rw [ckt.evalWire_of_ge inputs w hlt, protocolWireNoise_of_ge rand w hlt]
      set m : Fin C := ⟨w.1 - ℓ_I, by omega⟩
      set g := ckt.gate m
      set gr := rand.gateRand m
      have hgr : gr.Valid e d := hrand.2 m
      set prevVal : Fin (ℓ_I + m.1) → AdjoinRoot F := fun u ↦
        ckt.evalWire inputs ⟨u.1, by omega⟩
      set prevNoise : Fin (ℓ_I + m.1) → Polynomial B := fun u ↦
        protocolWireNoise rand ⟨u.1, by omega⟩
      have hprev :
          (fun u : Fin (ℓ_I + m.1) ↦
            protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩) =
          (fun u : Fin (ℓ_I + m.1) ↦ atomicShare F e α (prevVal u) (prevNoise u)) := by
        ext u i
        have hu : u.1 < ℓ_I + (w.1 - ℓ_I) := u.2
        have hu_lt : u.1 < w.1 := by omega
        exact congr_fun (ih u.1 hu_lt ⟨u.1, by omega⟩ rfl) i
      have hprevNoise :
          ∀ u : Fin (ℓ_I + m.1), prevNoise u ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1) :=
        fun u ↦ protocolWireNoise_mem_degreeLT hrand ⟨u.1, by omega⟩
      have hU :
          reconstructCompact F e Finset.univ α
            (multGateStep1U F e α g.s g.S g.sCoeff
              (fun u : Fin (ℓ_I + m.1) ↦
                protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩)
              gr.pair₁.r gr.pair₁.ρ gr.pair₁.Z) =
            g.evalLeft prevVal + gr.pair₁.r := by
        rw [hprev]
        exact multGate_step2_recover_U hF hF_deg he hd hn hα g.s g.S g.sCoeff prevVal
          (fun u _ ↦ hprevNoise u) gr.pair₁.r hgr.1.2.1 hgr.1.2.2
      have hV :
          reconstructCompact F e Finset.univ α
            (multGateStep1V F e α g.t g.R g.tCoeff
              (fun u : Fin (ℓ_I + m.1) ↦
                protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩)
              gr.pair₂.r gr.pair₂.ρ gr.pair₂.Z) =
            g.evalRight prevVal + gr.pair₂.r := by
        rw [hprev]
        exact multGate_step2_recover_V hF hF_deg he hd hn hα g.t g.R g.tCoeff prevVal
          (fun u _ ↦ hprevNoise u) gr.pair₂.r hgr.2.1.2.1 hgr.2.1.2.2
      have hW :
          reconstructCompact F e Finset.univ α
            (multGateStep3W F e α
              (reconstructCompact F e Finset.univ α
                (multGateStep1U F e α g.s g.S g.sCoeff
                  (fun u : Fin (ℓ_I + m.1) ↦
                    protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩)
                  gr.pair₁.r gr.pair₁.ρ gr.pair₁.Z))
              gr.zU gr.pair₁.r gr.pair₁.z
              (reconstructCompact F e Finset.univ α
                (multGateStep1V F e α g.t g.R g.tCoeff
                  (fun u : Fin (ℓ_I + m.1) ↦
                    protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩)
                  gr.pair₂.r gr.pair₂.ρ gr.pair₂.Z))
              gr.zV gr.pair₂.r gr.pair₂.z gr.pair₃.r gr.pair₃.ρ gr.pair₃.Z) =
            g.eval prevVal + gr.pair₃.r := by
        rw [hU, hV]
        exact multGate_step4_recover_W hF hF_deg he hd hn hα
          (g.evalLeft prevVal) gr.pair₁.r hgr.2.2.2.1 hgr.1.1
          (g.evalRight prevVal) gr.pair₂.r hgr.2.2.2.2.1 hgr.2.1.1
          gr.pair₃.r hgr.2.2.1.2.1 hgr.2.2.1.2.2
      ext i
      dsimp only
      rw [hW]
      exact multGate_step4_correct F e α (g.evalLeft prevVal) (g.evalRight prevVal)
        gr.pair₃.r gr.zW gr.pair₃.z i

/-- **Full Circuit Correctness of the Online MPC Protocol** (Section IV.D, lines 257–265). -/
theorem protocol_circuit_correct {n : ℕ} {F : Polynomial B} {e d ℓ_I C ℓ_O : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O)
    {rand : CircuitRandomness F ℓ_I C} (hrand : rand.Valid e d)
    (inputs : Fin ℓ_I → AdjoinRoot F) (o : Fin ℓ_O) :
    protocolEvalOutput ckt e α rand inputs o = ckt.evalOutput inputs o := by
  rw [protocolEvalOutput,
    protocol_wire_sharing_correct hF hF_deg he hd hn hα ckt hrand inputs (ckt.outputWire o)]
  exact inputGate_reconstruct_univ hF hF_deg he hd (by omega : d + 1 ≤ n) hα
    (ckt.evalOutput inputs o) (protocolWireNoise_mem_degreeLT hrand (ckt.outputWire o))

/-- **End-to-End Two-Phase Protocol Correctness** (Sections IV.B–D): executing Vandermonde
preprocessing across $b$ batches ($b \cdot m \ge 3\mathcal{C}$) followed by online circuit
evaluation reconstructs the exact plaintext output `ckt.evalOutput inputs o`. -/
theorem fullProtocol_circuit_correct {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) {α : Fin n → B} (hα : Function.Injective α)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O)
    (tape : FullProtocolTape F e d n b ℓ_I C)
    (inputs : Fin ℓ_I → AdjoinRoot F) (o : Fin ℓ_O) :
    fullProtocolEvalOutput ckt α hm hcap tape inputs o = ckt.evalOutput inputs o :=
  protocol_circuit_correct hF hF_deg he hd hn hα ckt
    (assembleCircuitRandomness_valid F α hm hcap tape.1 tape.2) inputs o

end FullCircuitProtocol

end

end Papers.arxiv_2610_27609
