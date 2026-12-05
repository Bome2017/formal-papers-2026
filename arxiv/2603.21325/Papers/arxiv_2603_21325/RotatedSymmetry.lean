module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.DynamicalSymmetry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Unified `\mathcal{H}_g so(N+1,2)` Algebra, Casimir, and Rotated Symmetry

## Main declarations

- `dynMetric`, `dynGen`, `dynStruct`, `dynGen_antisymm`, `dynStruct_symm`, `dynGen_free_limit`,
  `dynStruct_free_limit`, `commOp_dynGen`, `commOp_dynGen_free_limit`: `\mathcal{H}_g so(N+1,2)`.
- `dynVec1SqOp`, `dynVec2SqOp`, `dynGammaSqOp`, `dynVecSqOp`, `dynVec1SqOp_eq`, `dynVec2SqOp_eq`,
  `dynGammaSqOp_eq_radSq_momSq`, `dynGammaSqOp_eq`, `dynVecSqOp_eq`, `dynGenSqOp`, `dynGenSqOp_eq`,
  `dynCasimir`, `dynCasimir_eq`, `commOp_dynCasimir_dynGen`: vector squares and Casimir.
- `rotDynGen`, `rotDynVec1`, `rotDynVec2`, `rotDynGamma`, `rotDynVec`, `commOp_rotDynGen`,
  `rotDynGenSq_eq`, `rotDynVec1_eq`, `rotDynVec2_eq`, `commOp_equidistHam_rotDynVec1`,
  `rotDynPlus`, `rotDynMinus`, `commOp_rotConfGen1_rotDynPlus`, `commOp_rotConfGen1_rotDynMinus`,
  `commOp_rotDynPlus_rotDynMinus`, `commOp_equidistHam_rotDynPlus`,
  `commOp_equidistHam_rotDynMinus`: `\beta`-rotated algebra and ladder operators (`E < 0`).

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Sec. 4.1 (`718--868`,
  `\eqref{Lgen}`--`\eqref{cas-gen}`), Sec. 4.2 (`870--978`,
  `\eqref{bgenL}`--`\eqref{comThetaApm}`), App. B (`1539--1611`).

## Formalization notes

- `\eqref{comLLgen}` (`742`) & `\eqref{comLLgen'}` (`904`) signs repaired to match `\eqref{comLLt}`.
- `\eqref{AalSq}` (`830`): `+\eta_{\alpha\alpha}` repaired to `-\eta_{\alpha\alpha}`.
- `\eqref{bA}` (`922`): `(-1)^\sigma E` repaired to `(-1)^{\bar\sigma} E`;
  `+r p_r \pi` repaired to `-r p_r \pi`.
-/

namespace Papers.arxiv_2603_21325

public section

/-! ### Section 4.1: Unified `(N + 3)`-Dimensional Algebra `\mathcal{H}_g so(N+1,2)` -/

private theorem mul_swapOp {N : ℕ} (A B : Op N) : B * A = A * B - commOp A B := by
  rw [commOp_def]; abel
private theorem commOp_zero_left {N : ℕ} (A : Op N) : commOp 0 A = 0 := by simp [commOp_def]
private theorem commOp_zero_right {N : ℕ} (A : Op N) : commOp A 0 = 0 := by simp [commOp_def]
private theorem castAdd_lt_natAdd {N : ℕ} (i : Fin N) (α : Fin 3) :
    Fin.castAdd 3 i < Fin.natAdd N α := by
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

/-- Signature metric `\epsilon_a` of `so(N+1,2)`: `+1` on `1..N+1` and `-1` on `N+2, N+3`. -/
def dynMetric (N : ℕ) (a : Fin (N + 3)) : ℂ :=
  Sum.elim (fun _ ↦ (1 : ℂ)) minkowskiEta (finSumFinEquiv.symm a)
/-- Unfolding lemma for `dynMetric`. -/
theorem dynMetric_def (N : ℕ) (a : Fin (N + 3)) : dynMetric N a =
    Sum.elim (fun _ ↦ (1 : ℂ)) minkowskiEta (finSumFinEquiv.symm a) := by rw [dynMetric]
/-- Coordinate-block value of `dynMetric`. -/
@[simp] theorem dynMetric_castAdd {N : ℕ} (i : Fin N) : dynMetric N (Fin.castAdd 3 i) = 1 := by
  rw [dynMetric_def, finSumFinEquiv_symm_apply_castAdd]; rfl
/-- Conformal-block value of `dynMetric`. -/
@[simp] theorem dynMetric_natAdd {N : ℕ} (α : Fin 3) :
    dynMetric N (Fin.natAdd N α) = minkowskiEta α := by
  rw [dynMetric_def, finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Unified `(N+3)`-dimensional generator `\mathcal{L}_{ab}` (`\eqref{Lgen}`). -/
noncomputable def dynGen (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) : Op N :=
  Sum.elim (fun i ↦ Sum.elim (dunklAngMomOp g i)
    (fun α ↦ ![dynVec1 g i, dynVec2 g i, dynGamma g i] α) (finSumFinEquiv.symm b))
    (fun α ↦ Sum.elim (fun j ↦ -(![dynVec1 g j, dynVec2 g j, dynGamma g j] α))
      (fun β ↦ ![![0, confGen3 N, confGen2 N g], ![-confGen3 N, 0, confGen1 N g],
        ![-confGen2 N g, -confGen1 N g, 0]] α β) (finSumFinEquiv.symm b)) (finSumFinEquiv.symm a)
/-- Unfolding lemma for `dynGen`. -/
theorem dynGen_def (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) : dynGen N g a b =
    Sum.elim (fun i ↦ Sum.elim (dunklAngMomOp g i)
      (fun α ↦ ![dynVec1 g i, dynVec2 g i, dynGamma g i] α) (finSumFinEquiv.symm b))
      (fun α ↦ Sum.elim (fun j ↦ -(![dynVec1 g j, dynVec2 g j, dynGamma g j] α))
        (fun β ↦ ![![0, confGen3 N, confGen2 N g], ![-confGen3 N, 0, confGen1 N g],
          ![-confGen2 N g, -confGen1 N g, 0]] α β) (finSumFinEquiv.symm b))
      (finSumFinEquiv.symm a) := by rw [dynGen]
/-- Orbital angular-momentum block `\mathcal{L}_{ij} = L_{ij}`. -/
@[simp] theorem dynGen_castAdd_castAdd {N : ℕ} (g : ℝ) (i j : Fin N) :
    dynGen N g (Fin.castAdd 3 i) (Fin.castAdd 3 j) = dunklAngMomOp g i j := by
  rw [dynGen_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
/-- Upper-right vector block `\mathcal{L}_{i,N+1+\alpha}`. -/
@[simp] theorem dynGen_castAdd_natAdd {N : ℕ} (g : ℝ) (i : Fin N) (α : Fin 3) :
    dynGen N g (Fin.castAdd 3 i) (Fin.natAdd N α) =
      ![dynVec1 g i, dynVec2 g i, dynGamma g i] α := by
  rw [dynGen_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
/-- Lower-left vector block `\mathcal{L}_{N+1+\alpha,j}`. -/
@[simp] theorem dynGen_natAdd_castAdd {N : ℕ} (g : ℝ) (α : Fin 3) (j : Fin N) :
    dynGen N g (Fin.natAdd N α) (Fin.castAdd 3 j) =
      -(![dynVec1 g j, dynVec2 g j, dynGamma g j] α) := by
  rw [dynGen_def, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
/-- Lower-right conformal block `\mathcal{L}_{N+1+\alpha,N+1+\beta}`. -/
@[simp] theorem dynGen_natAdd_natAdd {N : ℕ} (g : ℝ) (α β : Fin 3) :
    dynGen N g (Fin.natAdd N α) (Fin.natAdd N β) = ![![0, confGen3 N, confGen2 N g],
      ![-confGen3 N, 0, confGen1 N g], ![-confGen2 N g, -confGen1 N g, 0]] α β := by
  rw [dynGen_def, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Deformed structure-constant matrix `\mathcal{S}_{ab}` (`\eqref{Sgen}`). -/
noncomputable def dynStruct (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) : Op N :=
  Sum.elim (fun i ↦ Sum.elim (exchangeMatOp g i) (fun _ ↦ 0) (finSumFinEquiv.symm b))
    (fun α ↦ Sum.elim (fun _ ↦ 0) (fun β ↦ if α = β then minkowskiEta α • 1 else 0)
      (finSumFinEquiv.symm b)) (finSumFinEquiv.symm a)
/-- Unfolding lemma for `dynStruct`. -/
theorem dynStruct_def (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) : dynStruct N g a b =
    Sum.elim (fun i ↦ Sum.elim (exchangeMatOp g i) (fun _ ↦ 0) (finSumFinEquiv.symm b))
      (fun α ↦ Sum.elim (fun _ ↦ 0) (fun β ↦ if α = β then minkowskiEta α • 1 else 0)
        (finSumFinEquiv.symm b)) (finSumFinEquiv.symm a) := by rw [dynStruct]
/-- Exchange-matrix block `\mathcal{S}_{ij} = S_{ij}`. -/
@[simp] theorem dynStruct_castAdd_castAdd {N : ℕ} (g : ℝ) (i j : Fin N) :
    dynStruct N g (Fin.castAdd 3 i) (Fin.castAdd 3 j) = exchangeMatOp g i j := by
  rw [dynStruct_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
/-- Off-diagonal upper-right block `\mathcal{S}_{i,N+1+\alpha} = 0`. -/
@[simp] theorem dynStruct_castAdd_natAdd {N : ℕ} (g : ℝ) (i : Fin N) (α : Fin 3) :
    dynStruct N g (Fin.castAdd 3 i) (Fin.natAdd N α) = 0 := by
  rw [dynStruct_def, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl
/-- Off-diagonal lower-left block `\mathcal{S}_{N+1+\alpha,j} = 0`. -/
@[simp] theorem dynStruct_natAdd_castAdd {N : ℕ} (g : ℝ) (α : Fin 3) (j : Fin N) :
    dynStruct N g (Fin.natAdd N α) (Fin.castAdd 3 j) = 0 := by
  rw [dynStruct_def, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]; rfl
/-- Diagonal conformal-block signature `\mathcal{S}_{N+1+\alpha,N+1+\beta}`. -/
@[simp] theorem dynStruct_natAdd_natAdd {N : ℕ} (g : ℝ) (α β : Fin 3) :
    dynStruct N g (Fin.natAdd N α) (Fin.natAdd N β) =
      if α = β then minkowskiEta α • 1 else 0 := by
  rw [dynStruct_def, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Antisymmetry `\mathcal{L}_{ba} = -\mathcal{L}_{ab}` (`dynCoul-archiv-final.tex:718`). -/
theorem dynGen_antisymm (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) :
    dynGen N g b a = -dynGen N g a b := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    [rw [dynGen_castAdd_castAdd, dynGen_castAdd_castAdd, dunklAngMomOp_antisymm];
     simp; simp; (next α β => fin_cases α <;> fin_cases β <;> simp)]
/-- Vanishing diagonal entries `\mathcal{L}_{aa} = 0`. -/
@[simp] theorem dynGen_self (N : ℕ) (g : ℝ) (a : Fin (N + 3)) : dynGen N g a a = 0 := by
  induction a using Fin.addCases <;> [simp; (next α => fin_cases α <;> simp)]
/-- Symmetry `\mathcal{S}_{ba} = \mathcal{S}_{ab}` (`dynCoul-archiv-final.tex:744`). -/
theorem dynStruct_symm (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) :
    dynStruct N g b a = dynStruct N g a b := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    [simp [exchangeMatOp_symm]; simp; simp;
     (next α β => by_cases h : α = β <;> simp [h, eq_comm])]
/-- Pure Coulomb (`g = 0`) limit of `\mathcal{S}_{ab}` (`dynCoul-archiv-final.tex:789--795`). -/
theorem dynStruct_free_limit (N : ℕ) (a b : Fin (N + 3)) :
    dynStruct N 0 a b = if a = b then dynMetric N a • 1 else 0 := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    [(next i j => by_cases h : i = j <;> simp [exchangeMatOp_def, h, Fin.castAdd_inj]);
     (next i α => simp [(castAdd_lt_natAdd i α).ne]);
     (next α j => simp [(castAdd_lt_natAdd j α).ne']);
     (next α β => by_cases h : α = β <;> simp [h, Fin.natAdd_inj])]

/-- Pure Coulomb (`g = 0`) limit of `\mathcal{L}_{ab}` (`dynCoul-archiv-final.tex:789--795`). -/
theorem dynGen_free_limit (N : ℕ) (a b : Fin (N + 3)) :
    dynGen N 0 a b =
      let K1 : Op N := (1 / 2 : ℂ) • (radOp N * (stdMomSqOp N + 1))
      let K2 : Op N := (1 / 2 : ℂ) • (radOp N * (stdMomSqOp N - 1))
      let A1 (i : Fin N) : Op N :=
        coordOp i * radInvOp N * K2 + Complex.I • (confGen3 N * pderivOp i)
      let A2 (i : Fin N) : Op N :=
        coordOp i * radInvOp N * K1 + Complex.I • (confGen3 N * pderivOp i)
      let G (i : Fin N) : Op N := (-Complex.I) • (radOp N * pderivOp i)
      Sum.elim (fun i ↦ Sum.elim (fun j ↦ (-Complex.I) • (coordOp i * pderivOp j -
          coordOp j * pderivOp i)) (fun α ↦ ![A1 i, A2 i, G i] α) (finSumFinEquiv.symm b))
        (fun α ↦ Sum.elim (fun j ↦ -(![A1 j, A2 j, G j] α))
          (fun β ↦ ![![0, confGen3 N, K2], ![-confGen3 N, 0, K1], ![-K2, -K1, 0]] α β)
          (finSumFinEquiv.symm b)) (finSumFinEquiv.symm a) := by
  have hm : momSqOp N 0 = stdMomSqOp N := by
    simp [momSqOp_def, stdMomSqOp_def, dunklMomOp_def, dunklOp_def]
  have hp (i : Fin N) : dunklMomOp (N := N) 0 i = -(Complex.I • pderivOp i) := by
    simp [dunklMomOp_def, dunklOp_def]
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    [simpa using dunklAngMomOp_free_limit _ _;
     (next i α => fin_cases α <;> simp [dynVec1_def, dynVec2_def, dynGamma_def, confGen1_def,
       confGen2_def, hm, hp, sub_neg_eq_add, neg_smul]);
     (next α j => fin_cases α <;> simp [dynVec1_def, dynVec2_def, dynGamma_def, confGen1_def,
       confGen2_def, hm, hp, sub_neg_eq_add, neg_smul]);
     (next α β => fin_cases α <;> fin_cases β <;> simp [confGen1_def, confGen2_def, hm])]

private noncomputable def dynRHS {N : ℕ} (g : ℝ) (a b c d : Fin (N + 3)) : Op N :=
  Complex.I • (dynGen N g a c * dynStruct N g d b + dynGen N g b d * dynStruct N g c a -
    dynGen N g a d * dynStruct N g c b - dynGen N g b c * dynStruct N g d a)
private theorem swap_ab {N : ℕ} {g : ℝ} {a b c d : Fin (N + 3)}
    (h : commOp (dynGen N g a b) (dynGen N g c d) = dynRHS g a b c d) :
    commOp (dynGen N g b a) (dynGen N g c d) = dynRHS g b a c d := by
  rw [dynGen_antisymm N g a b, commOp_neg_left, h, dynRHS]; simp only [← smul_neg]; congr 1; abel
private theorem swap_cd {N : ℕ} {g : ℝ} {a b c d : Fin (N + 3)}
    (h : commOp (dynGen N g a b) (dynGen N g c d) = dynRHS g a b c d) :
    commOp (dynGen N g a b) (dynGen N g d c) = dynRHS g a b d c := by
  rw [dynGen_antisymm N g c d, commOp_neg_right, h, dynRHS]; simp only [← smul_neg]; congr 1; abel
private theorem swap_pair {N : ℕ} {g : ℝ} {a b c d : Fin (N + 3)}
    (h : commOp (dynGen N g a b) (dynGen N g c d) = dynRHS g a b c d) :
    commOp (dynGen N g c d) (dynGen N g a b) = dynRHS g c d a b := by
  rw [commOp_antisymm, h]; simp only [dynRHS, dynGen_antisymm N g c a, dynGen_antisymm N g d b,
    dynGen_antisymm N g c b, dynGen_antisymm N g d a, dynStruct_symm N g b d,
    dynStruct_symm N g a c, dynStruct_symm N g a d, dynStruct_symm N g b c, neg_mul, ← smul_neg]
  congr 1; abel
private theorem commOp_dynGen_inl_inr_inl_inr {N : ℕ} (g : ℝ) (i j : Fin N) (α β : Fin 3) :
    commOp (dynGen N g (Fin.castAdd 3 i) (Fin.natAdd N α))
      (dynGen N g (Fin.castAdd 3 j) (Fin.natAdd N β)) =
      dynRHS g (Fin.castAdd 3 i) (Fin.natAdd N α) (Fin.castAdd 3 j) (Fin.natAdd N β) := by
  have h21 := commOp_antisymm (dynVec2 g i) (dynVec1 g j)
  have h31 := commOp_antisymm (dynGamma g i) (dynVec1 g j)
  have h32 := commOp_antisymm (dynGamma g i) (dynVec2 g j)
  fin_cases α <;> fin_cases β <;> simp [dynRHS, h21, h31, h32, commOp_dynVec1_dynVec1,
    commOp_dynVec1_dynVec2, commOp_dynVec1_dynGamma, commOp_dynVec2_dynVec2,
    commOp_dynVec2_dynGamma, commOp_dynGamma_dynGamma, exchangeMatOp_symm]
private theorem commOp_dynGen_inl_inr_inr_inr {N : ℕ} (g : ℝ) (i : Fin N) (α β γ : Fin 3) :
    commOp (dynGen N g (Fin.castAdd 3 i) (Fin.natAdd N α))
      (dynGen N g (Fin.natAdd N β) (Fin.natAdd N γ)) =
      dynRHS g (Fin.castAdd 3 i) (Fin.natAdd N α) (Fin.natAdd N β) (Fin.natAdd N γ) := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;>
    simp [dynRHS, commOp_zero_right, commOp_neg_right, commOp_antisymm _ (confGen1 N g),
      commOp_antisymm _ (confGen2 N g), commOp_antisymm _ (confGen3 N),
      commOp_confGen1_dynVec1, commOp_confGen1_dynVec2, commOp_confGen1_dynGamma,
      commOp_confGen2_dynVec1, commOp_confGen2_dynVec2, commOp_confGen2_dynGamma,
      commOp_confGen3_dynVec1, commOp_confGen3_dynVec2, commOp_confGen3_dynGamma]
private theorem commOp_dynGen_inr_inr_inr_inr {N : ℕ} (g : ℝ) (α β γ δ : Fin 3) :
    commOp (dynGen N g (Fin.natAdd N α) (Fin.natAdd N β))
      (dynGen N g (Fin.natAdd N γ) (Fin.natAdd N δ)) =
      dynRHS g (Fin.natAdd N α) (Fin.natAdd N β) (Fin.natAdd N γ) (Fin.natAdd N δ) := by
  have h12 := commOp_confGen1_confGen2 N g; have h23 := commOp_confGen2_confGen3 N g
  have h31 := commOp_confGen3_confGen1 N g
  have h21 := (commOp_antisymm (confGen2 N g) (confGen1 N g)).trans (congrArg Neg.neg h12)
  have h32 := (commOp_antisymm (confGen3 N) (confGen2 N g)).trans (by rw [h23, neg_smul, neg_neg])
  have h13 := (commOp_antisymm (confGen1 N g) (confGen3 N)).trans (congrArg Neg.neg h31)
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
    simp [dynRHS, commOp_zero_left, commOp_zero_right, commOp_neg_left, commOp_neg_right,
      h12, h23, h31, h21, h32, h13]

/-- Unified `\mathcal{H}_g so(N+1,2)` commutation relation (`\eqref{comLLgen}`,
repaired to match `\eqref{comLLt}`). -/
theorem commOp_dynGen (N : ℕ) (g : ℝ) (a b c d : Fin (N + 3)) :
    commOp (dynGen N g a b) (dynGen N g c d) = Complex.I • (
      dynGen N g a c * dynStruct N g d b + dynGen N g b d * dynStruct N g c a -
      dynGen N g a d * dynStruct N g c b - dynGen N g b c * dynStruct N g d a) := by
  change commOp (dynGen N g a b) (dynGen N g c d) = dynRHS g a b c d
  have h_llla (i j k : Fin N) (α : Fin 3) : commOp (dynGen N g (Fin.castAdd 3 i) (Fin.castAdd 3 j))
      (dynGen N g (Fin.castAdd 3 k) (Fin.natAdd N α)) =
      dynRHS g (Fin.castAdd 3 i) (Fin.castAdd 3 j) (Fin.castAdd 3 k) (Fin.natAdd N α) := by
    fin_cases α <;> simp [dynRHS, commOp_dunklAngMomOp_dynVec1, commOp_dunklAngMomOp_dynVec2,
      commOp_dunklAngMomOp_dynGamma, exchangeMatOp_symm, sub_eq_add_neg, add_comm]
  have h_llaa (i j : Fin N) (α β : Fin 3) : commOp (dynGen N g (Fin.castAdd 3 i) (Fin.castAdd 3 j))
      (dynGen N g (Fin.natAdd N α) (Fin.natAdd N β)) =
      dynRHS g (Fin.castAdd 3 i) (Fin.castAdd 3 j) (Fin.natAdd N α) (Fin.natAdd N β) := by
    have h0 := commOp_dunklAngMomOp_confGen g i j 0; have h1 := commOp_dunklAngMomOp_confGen g i j 1
    have h2 := commOp_dunklAngMomOp_confGen g i j 2
    simp only [confGen_zero, confGen_one, confGen_two] at h0 h1 h2
    fin_cases α <;> fin_cases β <;> simp [dynRHS, commOp_zero_right, commOp_neg_right, h0, h1, h2]
  have h2 := @commOp_dynGen_inl_inr_inl_inr N g; have h3 := @commOp_dynGen_inl_inr_inr_inr N g
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    induction c using Fin.addCases <;> induction d using Fin.addCases <;>
    [simp [dynRHS, commOp_dunklAngMomOp]; exact h_llla _ _ _ _; exact swap_cd (h_llla _ _ _ _);
     exact h_llaa _ _ _ _; exact swap_pair (h_llla _ _ _ _); exact h2 _ _ _ _;
     exact swap_cd (h2 _ _ _ _); exact h3 _ _ _ _; exact swap_ab (swap_pair (h_llla _ _ _ _));
     exact swap_ab (h2 _ _ _ _); exact swap_ab (swap_cd (h2 _ _ _ _)); exact swap_ab (h3 _ _ _ _);
     exact swap_pair (h_llaa _ _ _ _); exact swap_pair (h3 _ _ _ _);
     exact swap_cd (swap_pair (h3 _ _ _ _)); exact commOp_dynGen_inr_inr_inr_inr g _ _ _ _]

/-- Pure Coulomb (`g = 0`) Lie bracket of `so(N+1,2)` (`dynCoul-archiv-final.tex:789--795`). -/
theorem commOp_dynGen_free_limit (N : ℕ) (a b c d : Fin (N + 3)) :
    commOp (dynGen N 0 a b) (dynGen N 0 c d) = Complex.I • (
      (if d = b then dynMetric N b • dynGen N 0 a c else 0) +
      (if c = a then dynMetric N a • dynGen N 0 b d else 0) -
      (if c = b then dynMetric N b • dynGen N 0 a d else 0) -
      (if d = a then dynMetric N a • dynGen N 0 b c else 0)) := by
  rw [commOp_dynGen]; simp only [dynStruct_free_limit]; split_ifs <;> simp_all

/-! ### Appendix B: Vector Squares and `\mathcal{H}_g so(N+1,2)` Casimir -/

/-- Radial scalar product `x · (iπ) = i K_3 + S - (N-1)/2` (`\eqref{x.pi}`). -/
theorem sum_coordOp_mul_I_dunklMomOp_eq_confGen3 (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, coordOp i * (Complex.I • dunklMomOp g i) =
      Complex.I • confGen3 N + exchangeSumOp N g - (((N : ℂ) - 1) / 2) • 1 := by
  rw [sum_coordOp_mul_I_dunklMomOp, confGen3_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul]; module
/-- Radial scalar product `x · π = K_3 - i (S - (N-1)/2)` (`\eqref{x.pi}`). -/
theorem sum_coordOp_mul_dunklMomOp_eq_confGen3 (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, coordOp i * dunklMomOp g i =
      confGen3 N - Complex.I • (exchangeSumOp N g - (((N : ℂ) - 1) / 2) • 1) := by
  rw [sum_coordOp_mul_dunklMomOp, confGen3_def]; simp only [smul_add, smul_sub]; module
/-- Squared first dynamical vector `A_1^2 = ∑_i A_{1i}^2` (`\eqref{Asq}`). -/
noncomputable def dynVec1SqOp (N : ℕ) (g : ℝ) : Op N := ∑ i : Fin N, dynVec1 g i * dynVec1 g i
/-- Unfolding lemma for `dynVec1SqOp`. -/
theorem dynVec1SqOp_def (N : ℕ) (g : ℝ) :
    dynVec1SqOp N g = ∑ i, dynVec1 g i * dynVec1 g i := by rw [dynVec1SqOp]
/-- Squared second dynamical vector `A_2^2 = ∑_i A_{2i}^2` (`\eqref{Msq}`). -/
noncomputable def dynVec2SqOp (N : ℕ) (g : ℝ) : Op N := ∑ i : Fin N, dynVec2 g i * dynVec2 g i
/-- Unfolding lemma for `dynVec2SqOp`. -/
theorem dynVec2SqOp_def (N : ℕ) (g : ℝ) :
    dynVec2SqOp N g = ∑ i, dynVec2 g i * dynVec2 g i := by rw [dynVec2SqOp]
/-- Squared third dynamical vector `\Gamma^2 = ∑_i \Gamma_i^2` (`\eqref{Gsq}`). -/
noncomputable def dynGammaSqOp (N : ℕ) (g : ℝ) : Op N := ∑ i : Fin N, dynGamma g i * dynGamma g i
/-- Unfolding lemma for `dynGammaSqOp`. -/
theorem dynGammaSqOp_def (N : ℕ) (g : ℝ) :
    dynGammaSqOp N g = ∑ i, dynGamma g i * dynGamma g i := by rw [dynGammaSqOp]
/-- Squared dynamical vector `A_\alpha^2 = ∑_i A_{\alpha i}^2` (`\eqref{AalSq}`). -/
noncomputable def dynVecSqOp (N : ℕ) (g : ℝ) (α : Fin 3) : Op N :=
  ∑ i : Fin N, dynVec g α i * dynVec g α i
/-- Unfolding lemma for `dynVecSqOp`. -/
theorem dynVecSqOp_def (N : ℕ) (g : ℝ) (α : Fin 3) :
    dynVecSqOp N g α = ∑ i, dynVec g α i * dynVec g α i := by rw [dynVecSqOp]
/-- First component `dynVecSqOp N g 0 = dynVec1SqOp N g`. -/
@[simp] theorem dynVecSqOp_zero (N : ℕ) (g : ℝ) : dynVecSqOp N g 0 = dynVec1SqOp N g := by
  simp [dynVecSqOp_def, dynVec1SqOp_def]
/-- Second component `dynVecSqOp N g 1 = dynVec2SqOp N g`. -/
@[simp] theorem dynVecSqOp_one (N : ℕ) (g : ℝ) : dynVecSqOp N g 1 = dynVec2SqOp N g := by
  simp [dynVecSqOp_def, dynVec2SqOp_def]
/-- Third component `dynVecSqOp N g 2 = dynGammaSqOp N g`. -/
@[simp] theorem dynVecSqOp_two (N : ℕ) (g : ℝ) : dynVecSqOp N g 2 = dynGammaSqOp N g := by
  simp [dynVecSqOp_def, dynGammaSqOp_def]

private theorem dynVec_sigma_sq_aux (N : ℕ) (g : ℝ) (K : Op N) (s : ℂ)
    (hK_rad : (2 : ℂ) • (radInvOp N * K) = momSqOp N g - s • 1)
    (hK_X : K * (Complex.I • confGen3 N - 1) = (Complex.I • confGen3 N) * K + s • radOp N)
    (hK_xr : ∀ i : Fin N, commOp K (coordOp i * radInvOp N) = (-Complex.I) • dunklMomOp g i +
      Complex.I • (coordOp i * radInvOp N * radInvOp N * confGen3 N))
    (hK_p : ∀ i : Fin N, commOp K (dunklMomOp g i) =
      Complex.I • (coordOp i * radInvOp N * radInvOp N * K)) :
    ∑ i : Fin N, (coordOp i * radInvOp N * K - confGen3 N * dunklMomOp g i) *
        (coordOp i * radInvOp N * K - confGen3 N * dunklMomOp g i) =
      K * K + s • (confGen3 N * confGen3 N + exchangeSumOp N g - (((N : ℂ) - 1) / 2) • 1) := by
  let X : Op N := Complex.I • confGen3 N
  let D : Op N := exchangeSumOp N g - (((N : ℂ) - 1) / 2) • 1
  have hri_x (i : Fin N) := commOp_eq_zero_iff.mp (commOp_radInvOp_coordOp i)
  have hK3_eq : confGen3 N = (-Complex.I) • X := by
    dsimp [X]; rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hX_eul : X = eulerOp N + (((N : ℂ) - 1) / 2) • 1 := by
    dsimp [X]; rw [confGen3_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hX_comm (A : Op N) : commOp X A = commOp (eulerOp N) A := by
    rw [hX_eul, commOp_add_left, commOp_smul_left, commOp_one_left, smul_zero, add_zero]
  have hX_ri : X * radInvOp N = radInvOp N * (X - 1) := by
    rw [mul_swapOp (radInvOp N) X, commOp_antisymm, hX_comm, commOp_eulerOp_radInvOp, mul_sub,
      mul_one]; abel
  have hX_R : X * radOp N = radOp N * (X + 1) := by
    rw [mul_swapOp (radOp N) X, commOp_antisymm, hX_comm, commOp_eulerOp_radOp, mul_add, mul_one]
    abel
  have hX_p (i : Fin N) : X * dunklMomOp g i = dunklMomOp g i * (X - 1) := by
    rw [mul_swapOp (dunklMomOp g i) X, commOp_antisymm, hX_comm, commOp_eulerOp_dunklMomOp,
      mul_sub, mul_one]; abel
  have hp_X (i : Fin N) : dunklMomOp g i * X = (X + 1) * dunklMomOp g i := by
    rw [mul_swapOp X (dunklMomOp g i), hX_comm, commOp_eulerOp_dunklMomOp, add_mul, one_mul]; abel
  have hD_comm {A : Op N} (h : commOp (exchangeSumOp N g) A = 0) : D * A = A * D := by
    dsimp [D]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      commOp_eq_zero_iff.mp h]
  have hD_X := hD_comm (by rw [commOp_antisymm, hX_comm, commOp_antisymm,
    commOp_exchangeSumOp_eulerOp]; simp : commOp _ X = 0)
  have hxpi : (∑ i : Fin N, coordOp i * dunklMomOp g i) = (-Complex.I) • (X + D) := by
    rw [sum_coordOp_mul_dunklMomOp, hX_eul]; dsimp [D]; congr 1; abel
  have hxrxr (i : Fin N) : coordOp i * radInvOp N * coordOp i * radInvOp N =
      coordOp i * coordOp i * radInvOp N * radInvOp N := by
    rw [mul_assoc (coordOp i) (radInvOp N), hri_x i, ← mul_assoc]
  have hxrd (i : Fin N) : coordOp i * radInvOp N * dunklMomOp g i =
      radInvOp N * (coordOp i * dunklMomOp g i) := by rw [← hri_x i, mul_assoc]
  have hsum_x2 (Z : Op N) :
      (∑ i : Fin N, (coordOp i * coordOp i) * (radInvOp N * radInvOp N * Z)) = Z := by
    rw [← Finset.sum_mul, ← radOp_sq_eq_sum_coordOp_sq]; simp only [← mul_assoc]
    rw [mul_assoc (radOp N), radOp_mul_radInvOp, mul_one, radOp_mul_radInvOp, one_mul]
  have hsum_xp : (∑ i : Fin N, radInvOp N * (coordOp i * dunklMomOp g i) * K) =
      (-Complex.I) • (radInvOp N * (X + D) * K) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hxpi, mul_smul_comm, smul_mul_assoc]
  have hT1 : (∑ i : Fin N, coordOp i * radInvOp N * K * (coordOp i * radInvOp N * K)) =
      K * K - radInvOp N * D * K := by
    have ht (i : Fin N) : coordOp i * radInvOp N * K * (coordOp i * radInvOp N * K) =
        coordOp i * coordOp i * (radInvOp N * radInvOp N * (K * K)) -
          Complex.I • (radInvOp N * (coordOp i * dunklMomOp g i) * K) +
          Complex.I • (coordOp i * coordOp i *
            (radInvOp N * radInvOp N * (radInvOp N * confGen3 N * K))) := by
      rw [← mul_assoc (coordOp i * radInvOp N * K), mul_assoc (coordOp i * radInvOp N) K,
        mul_swapOp (coordOp i * radInvOp N) K, commOp_antisymm, hK_xr i]
      simp only [sub_neg_eq_add, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
        hxrxr i, hxrd i]; module
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_x2,
      hsum_xp, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [← smul_mul_assoc, ← mul_smul_comm]; dsimp [X]; simp only [mul_add, add_mul]; abel
  have hT2 : (∑ i : Fin N, confGen3 N * dunklMomOp g i * (confGen3 N * dunklMomOp g i)) =
      -(X * (X + 1) * momSqOp N g) := by
    have ht (i : Fin N) : confGen3 N * dunklMomOp g i * (confGen3 N * dunklMomOp g i) =
        -(X * (X + 1) * (dunklMomOp g i * dunklMomOp g i)) := by
      rw [hK3_eq]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
        neg_one_smul]
      rw [mul_assoc X, ← mul_assoc (dunklMomOp g i), hp_X i]; noncomm_ring
    simp_rw [ht, Finset.sum_neg_distrib, ← Finset.mul_sum, ← momSqOp_def]
  have hT3 : (∑ i : Fin N, coordOp i * radInvOp N * K * (confGen3 N * dunklMomOp g i)) =
      -(radInvOp N * (X + D - 1) * X * K + s • (X + D)) := by
    have ht (i : Fin N) : coordOp i * radInvOp N * K * (confGen3 N * dunklMomOp g i) =
        (-(Complex.I • (radInvOp N * (coordOp i * dunklMomOp g i) * K)) +
          coordOp i * coordOp i * (radInvOp N * radInvOp N * (radInvOp N * K))) * (X - 1) := by
      rw [hK3_eq, smul_mul_assoc, hX_p i, ← smul_mul_assoc, ← mul_assoc, mul_smul_comm,
        mul_assoc (coordOp i * radInvOp N) K,
        show K * dunklMomOp g i = dunklMomOp g i * K +
            Complex.I • (coordOp i * radInvOp N * radInvOp N * K) by
          rw [mul_swapOp (dunklMomOp g i) K, commOp_antisymm, hK_p i]; abel,
        mul_add, mul_smul_comm, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        neg_smul]
      simp only [← mul_assoc]; rw [hxrd i, hxrxr i]; simp only [← mul_assoc]
    simp_rw [ht, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum, hsum_xp, hsum_x2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [show (-(radInvOp N * (X + D) * K) + radInvOp N * K) * (X - 1) =
        -((radInvOp N * (X + D) - radInvOp N) * (K * (X - 1))) by noncomm_ring, hK_X, mul_add,
      show (radInvOp N * (X + D) - radInvOp N) * (s • radOp N) = s • (X + D) by
        rw [sub_mul, mul_smul_comm, mul_smul_comm, ← smul_sub]; congr 1
        rw [mul_assoc (radInvOp N), add_mul, hX_R, hD_comm (commOp_exchangeSumOp_radOp N g),
          ← mul_add, ← mul_assoc, radInvOp_mul_radOp, one_mul]; abel]
    simp only [sub_mul, mul_sub, add_mul, one_mul, mul_assoc, neg_add_rev]; abel
  have hT4 : (∑ i : Fin N, confGen3 N * dunklMomOp g i * (coordOp i * radInvOp N * K)) =
      -(radInvOp N * (X - 1) * (X - D) * K) := by
    have hsum : (∑ i : Fin N, confGen3 N * dunklMomOp g i * (coordOp i * radInvOp N * K)) =
        confGen3 N * (∑ i : Fin N, dunklMomOp g i * coordOp i) * (radInvOp N * K) := by
      simp_rw [show ∀ i : Fin N, confGen3 N * dunklMomOp g i * (coordOp i * radInvOp N * K) =
        confGen3 N * (dunklMomOp g i * coordOp i) * (radInvOp N * K) by intro; noncomm_ring,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have hXD : (X - D + 1) * radInvOp N = radInvOp N * (X - D) := by
      rw [add_mul, sub_mul, one_mul, hX_ri, hD_comm (commOp_exchangeSumOp_radInvOp N g)]
      simp only [mul_sub, mul_one]; abel
    rw [hsum, sum_dunklMomOp_mul_coordOp,
      show eulerOp N + (N : ℂ) • 1 - exchangeSumOp N g = X - D + 1 by
        rw [hX_eul, show (N : ℂ) • (1 : Op N) = (((N : ℂ) - 1) / 2 + ((N : ℂ) - 1) / 2 + 1) • 1
          by congr 1; ring, add_smul, add_smul, one_smul]; dsimp [D]; abel,
      hK3_eq]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul, mul_assoc X, ← mul_assoc (X - D + 1), hXD]
    simp only [← mul_assoc]; rw [hX_ri]
  have hprod : -(radInvOp N * D * K) + radInvOp N * (X + D - 1) * X * K +
      radInvOp N * (X - 1) * (X - D) * K = X * (X + 1) * (momSqOp N g - s • 1) := by
    have hriX : radInvOp N * X = (X + 1) * radInvOp N := by
      rw [add_mul, one_mul, hX_ri, mul_sub, mul_one]; abel
    rw [← neg_mul, ← add_mul, ← add_mul,
      show -(radInvOp N * D) + radInvOp N * (X + D - 1) * X + radInvOp N * (X - 1) * (X - D) =
          (2 : ℂ) • (radInvOp N * X * (X - 1)) by
        simp only [mul_assoc, add_mul, sub_mul, mul_sub, mul_add, mul_one, ← hD_X]
        rw [two_smul]; abel,
      smul_mul_assoc, hriX, mul_assoc (X + 1), ← hX_ri, ← mul_assoc (X + 1),
      show (X + 1) * X = X * (X + 1) by noncomm_ring, mul_assoc (X * (X + 1)), ← mul_smul_comm,
      hK_rad]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, hT1, hT2, hT3, hT4]
  rw [show K * K - radInvOp N * D * K - -(radInvOp N * (X + D - 1) * X * K + s • (X + D)) -
      (-(radInvOp N * (X - 1) * (X - D) * K) - -(X * (X + 1) * momSqOp N g)) =
      K * K + (-(radInvOp N * D * K) + radInvOp N * (X + D - 1) * X * K +
        radInvOp N * (X - 1) * (X - D) * K) - X * (X + 1) * momSqOp N g + s • (X + D) by abel,
    hprod, mul_sub,
    show K * K + (X * (X + 1) * momSqOp N g - X * (X + 1) * (s • 1)) -
        X * (X + 1) * momSqOp N g + s • (X + D) = K * K + s • (-(X * X) + D) by
      rw [mul_smul_comm, mul_one, mul_add, mul_one]; module,
    show -(X * X) = confGen3 N * confGen3 N by
      dsimp [X]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
        neg_neg]]
  dsimp [D]; rw [add_sub_assoc]

/-- Square of `A_1`: `A_1^2 = K_2^2 + K_3^2 + S - (N-1)/2` (`\eqref{Asq}`). -/
theorem dynVec1SqOp_eq (N : ℕ) (g : ℝ) : dynVec1SqOp N g =
    confGen2 N g * confGen2 N g + confGen3 N * confGen3 N + exchangeSumOp N g -
      (((N : ℂ) - 1) / 2) • 1 := by
  have h := dynVec_sigma_sq_aux N g (confGen2 N g) 1
    (by rw [← bOp_one, bOp_one_eq, smul_smul]; norm_num)
    (by rw [mul_swapOp (confGen2 N g), commOp_smul_right, commOp_confGen2_confGen3, smul_smul,
      mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← confGen1_sub_confGen2 N g, mul_sub, mul_one,
      one_smul]; abel) (commOp_confGen2_coordDivRad g) (commOp_confGen2_dunklMomOp g)
  rw [dynVec1SqOp_def]; simp_rw [dynVec1_def]; rw [h, one_smul]; abel
/-- Square of `A_2`: `A_2^2 = K_1^2 - K_3^2 - S + (N-1)/2` (`\eqref{Msq}`). -/
theorem dynVec2SqOp_eq (N : ℕ) (g : ℝ) : dynVec2SqOp N g =
    confGen1 N g * confGen1 N g - confGen3 N * confGen3 N - exchangeSumOp N g +
      (((N : ℂ) - 1) / 2) • 1 := by
  have h := dynVec_sigma_sq_aux N g (confGen1 N g) (-1)
    (by rw [← bOp_zero, bOp_zero_eq, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
      neg_one_smul, sub_neg_eq_add])
    (by rw [mul_swapOp (confGen1 N g), commOp_smul_right, commOp_antisymm (confGen1 N g),
      commOp_confGen3_confGen1, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      ← confGen1_sub_confGen2 N g, mul_sub, mul_one, neg_one_smul]; abel)
    (commOp_confGen1_coordDivRad g) (commOp_confGen1_dunklMomOp g)
  rw [dynVec2SqOp_def]; simp_rw [dynVec2_def]; rw [h, neg_one_smul]; module
/-- Radial decomposition `\Gamma^2 = r^2 \pi^2 - i x \cdot \pi` (`\eqref{Gsq'}`). -/
theorem dynGammaSqOp_eq_radSq_momSq (N : ℕ) (g : ℝ) : dynGammaSqOp N g =
    radOp N * radOp N * momSqOp N g - Complex.I • ∑ i : Fin N, coordOp i * dunklMomOp g i := by
  have hterm (i : Fin N) : dynGamma g i * dynGamma g i =
      radOp N * radOp N * (dunklMomOp g i * dunklMomOp g i) -
        Complex.I • (coordOp i * dunklMomOp g i) := by
    rw [dynGamma_def, mul_assoc (radOp N), ← mul_assoc (dunklMomOp g i) (radOp N),
      mul_swapOp (radOp N) (dunklMomOp g i), commOp_antisymm (radOp N), commOp_dunklMomOp_radOp,
      neg_smul, neg_neg, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, ← mul_assoc (radOp N),
      ← mul_assoc (radOp N), smul_mul_assoc, mul_smul_comm, mul_assoc (coordOp i),
      ← mul_assoc (radOp N) (coordOp i), commOp_eq_zero_iff.mp (commOp_radOp_coordOp i),
      mul_assoc (coordOp i), ← mul_assoc (radOp N), radOp_mul_radInvOp, one_mul]; module
  simp_rw [dynGammaSqOp_def, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.smul_sum,
    ← momSqOp_def]
/-- Square of `\Gamma`: `\Gamma^2 = K_1^2 - K_2^2 - S + (N-1)/2` (`\eqref{Gsq}`). -/
theorem dynGammaSqOp_eq (N : ℕ) (g : ℝ) : dynGammaSqOp N g =
    confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - exchangeSumOp N g +
      (((N : ℂ) - 1) / 2) • 1 := by
  have h := confCasimir_eq_mul_diff N g
  rw [confCasimir_def, confGen1_sub_confGen2, confGen1_add_confGen2, ← mul_assoc] at h
  rw [dynGammaSqOp_eq_radSq_momSq, sum_coordOp_mul_dunklMomOp_eq_confGen3, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, sub_add_eq_sub_sub,
    show radOp N * radOp N * momSqOp N g - Complex.I • confGen3 N =
      confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g by
      rw [← sub_add_cancel (radOp N * radOp N * momSqOp N g - Complex.I • confGen3 N)
        (confGen3 N * confGen3 N), ← h]; abel]; abel
/-- Unified square `A_\alpha^2 = K_\alpha^2 - \eta_{\alpha\alpha}(K^2 - S + (N-1)/2)`
(repaired `\eqref{AalSq}`). -/
theorem dynVecSqOp_eq (N : ℕ) (g : ℝ) (α : Fin 3) : dynVecSqOp N g α =
    confGen N g α * confGen N g α - minkowskiEta α • (confCasimir N g - exchangeSumOp N g +
      (((N : ℂ) - 1) / 2) • 1) := by
  fin_cases α <;>
    [simp [dynVec1SqOp_eq, confCasimir_def]; simp [dynVec2SqOp_eq, confCasimir_def];
     simp [dynGammaSqOp_eq, confCasimir_def]] <;> abel

/-- Signature-weighted squared sum `\mathcal{L}^2` (`\eqref{calLsq}`). -/
noncomputable def dynGenSqOp (N : ℕ) (g : ℝ) : Op N :=
  ∑ a : Fin (N + 3), ∑ b ∈ Finset.univ.filter (fun b : Fin (N + 3) ↦ a < b),
    (dynMetric N a * dynMetric N b) • (dynGen N g a b * dynGen N g a b)
/-- Unfolding lemma for `dynGenSqOp`. -/
theorem dynGenSqOp_def (N : ℕ) (g : ℝ) : dynGenSqOp N g = ∑ a : Fin (N + 3),
    ∑ b ∈ Finset.univ.filter (fun b : Fin (N + 3) ↦ a < b),
      (dynMetric N a * dynMetric N b) • (dynGen N g a b * dynGen N g a b) := by rw [dynGenSqOp]
/-- Block expansion `\mathcal{L}^2 = L^2 + A_1^2 - A_2^2 - \Gamma^2 + K_1^2 - K_2^2 - K_3^2`. -/
theorem dynGenSqOp_eq_expanded (N : ℕ) (g : ℝ) : dynGenSqOp N g =
    angMomSqOp N g + dynVec1SqOp N g - dynVec2SqOp N g - dynGammaSqOp N g +
      confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N := by
  rw [dynGenSqOp_def]; simp_rw [Finset.sum_filter, Fin.sum_univ_add, Finset.sum_add_distrib]
  refine (show _ = angMomSqOp N g + (dynVec1SqOp N g - dynVec2SqOp N g - dynGammaSqOp N g) +
    (0 + (confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N))
    from congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)).trans (by abel)
  · rw [angMomSqOp_def, Finset.sum_congr rfl]; intro i _; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.lt_def, Fin.val_castAdd, dynMetric_castAdd, dynGen_castAdd_castAdd, mul_one,
        one_smul]
  · simp [castAdd_lt_natAdd, Fin.sum_univ_three, Finset.sum_add_distrib, ← dynVec1SqOp_def,
      ← dynVec2SqOp_def, ← dynGammaSqOp_def]; abel
  · simp [not_lt.mpr (castAdd_lt_natAdd _ _).le]
  · simp_rw [Fin.sum_univ_three, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]; simp; abel
/-- Evaluation `\mathcal{L}^2 = -S(S - N - 1) - (N-1)(N+3)/4` (`\eqref{calLsq}`). -/
theorem dynGenSqOp_eq (N : ℕ) (g : ℝ) : dynGenSqOp N g =
    -exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) + 1) • 1) -
      ((((N : ℂ) - 1) * ((N : ℂ) + 3)) / 4) • 1 := by
  let S := exchangeSumOp N g; let c : ℂ := ((N : ℂ) - 1) / 2
  rw [dynGenSqOp_eq_expanded, angMomSqOp_eq_confCasimir_sub, dynVec1SqOp_eq, dynVec2SqOp_eq,
    dynGammaSqOp_eq, confCasimir_def,
    show confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N -
        (S - c • 1) * (S - (((N : ℂ) - 3) / 2) • 1) +
        (confGen2 N g * confGen2 N g + confGen3 N * confGen3 N + S - c • 1) -
        (confGen1 N g * confGen1 N g - confGen3 N * confGen3 N - S + c • 1) -
        (confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - S + c • 1) +
        confGen1 N g * confGen1 N g - confGen2 N g * confGen2 N g - confGen3 N * confGen3 N =
        -((S - c • 1) * (S - (((N : ℂ) - 3) / 2) • 1)) + (3 : ℂ) • (S - c • 1) by module,
    show (N : ℂ) + 1 = c + (((N : ℂ) - 3) / 2) + 3 by dsimp [c]; ring,
    show (((N : ℂ) - 1) * ((N : ℂ) + 3)) / 4 = c * (((N : ℂ) - 3) / 2) + 3 * c by dsimp [c]; ring]
  simp only [mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, neg_mul,
    smul_sub, smul_smul, add_smul]; module

/-- Casimir operator `\mathcal{H}_\Omega = \mathcal{L}^2 + S(S - N - 1)` (`\eqref{cas-gen}`). -/
noncomputable def dynCasimir (N : ℕ) (g : ℝ) : Op N :=
  dynGenSqOp N g + exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) + 1) • 1)
/-- Unfolding lemma for `dynCasimir`. -/
theorem dynCasimir_def (N : ℕ) (g : ℝ) : dynCasimir N g =
    dynGenSqOp N g + exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) + 1) • 1) := by
  rw [dynCasimir]
/-- Scalar Casimir evaluation `\mathcal{H}_\Omega = -(N-1)(N+3)/4` (`\eqref{cas-gen}`). -/
theorem dynCasimir_eq (N : ℕ) (g : ℝ) :
    dynCasimir N g = -((((N : ℂ) - 1) * ((N : ℂ) + 3)) / 4) • 1 := by
  rw [dynCasimir_def, dynGenSqOp_eq, neg_mul, neg_smul]; abel
/-- Casimir invariance `[\mathcal{H}_\Omega, \mathcal{L}_{ab}] = 0`
(`dynCoul-archiv-final.tex:852`). -/
theorem commOp_dynCasimir_dynGen (N : ℕ) (g : ℝ) (a b : Fin (N + 3)) :
    commOp (dynCasimir N g) (dynGen N g a b) = 0 := by
  rw [dynCasimir_eq, neg_smul, commOp_neg_left, commOp_smul_left, commOp_one_left]; simp

/-! ### Section 4.2: Rotated Dynamical Algebra and Ladder Operators -/

private theorem dilationOp_conj_add {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A + B) * dilationOp N β =
      dilationOp N (-β) * A * dilationOp N β + dilationOp N (-β) * B * dilationOp N β := by
  rw [mul_add, add_mul]
private theorem dilationOp_conj_sub {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A - B) * dilationOp N β =
      dilationOp N (-β) * A * dilationOp N β - dilationOp N (-β) * B * dilationOp N β := by
  rw [mul_sub, sub_mul]
private theorem dilationOp_conj_smul {N : ℕ} (β : ℝ) (c : ℂ) (A : Op N) :
    dilationOp N (-β) * (c • A) * dilationOp N β =
      c • (dilationOp N (-β) * A * dilationOp N β) := by rw [mul_smul_comm, smul_mul_assoc]
private theorem dilationOp_conj_mul {N : ℕ} (β : ℝ) (A B : Op N) :
    dilationOp N (-β) * (A * B) * dilationOp N β =
      (dilationOp N (-β) * A * dilationOp N β) * (dilationOp N (-β) * B * dilationOp N β) := by
  rw [show A * B = A * (dilationOp N β * dilationOp N (-β)) * B by simp]; simp only [mul_assoc]
private theorem dilationOp_conj_commOp {N : ℕ} (β : ℝ) (A B : Op N) :
    commOp (dilationOp N (-β) * A * dilationOp N β) (dilationOp N (-β) * B * dilationOp N β) =
      dilationOp N (-β) * commOp A B * dilationOp N β := by
  rw [commOp_def, ← dilationOp_conj_mul, ← dilationOp_conj_mul, ← dilationOp_conj_sub, ← commOp_def]
private theorem dilationOp_conj_scale_cancel {N : ℕ} (β : ℝ) {A B : Op N}
    (hA : dilationOp N (-β) * A * dilationOp N β = (Real.exp (-β) : ℂ) • A)
    (hB : dilationOp N (-β) * B * dilationOp N β = (Real.exp β : ℂ) • B) :
    dilationOp N (-β) * (A * B) * dilationOp N β = A * B := by
  rw [dilationOp_conj_mul, hA, hB, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

/-- Rotated unified generator `\bar{\mathcal{L}}_{ab}` (`\eqref{bgenL}`). -/
noncomputable def rotDynGen (N : ℕ) (g E : ℝ) (a b : Fin (N + 3)) : Op N :=
  dilationOp N (-betaAngle E) * dynGen N g a b * dilationOp N (betaAngle E)
/-- Unfolding lemma for `rotDynGen`. -/
theorem rotDynGen_def (N : ℕ) (g E : ℝ) (a b : Fin (N + 3)) : rotDynGen N g E a b =
    dilationOp N (-betaAngle E) * dynGen N g a b * dilationOp N (betaAngle E) := by rw [rotDynGen]
/-- Rotated first dynamical vector `\bar A_{1i}` (`\eqref{bKA}`). -/
noncomputable def rotDynVec1 (N : ℕ) (g E : ℝ) (i : Fin N) : Op N :=
  dilationOp N (-betaAngle E) * dynVec1 g i * dilationOp N (betaAngle E)
/-- Unfolding lemma for `rotDynVec1`. -/
theorem rotDynVec1_def (N : ℕ) (g E : ℝ) (i : Fin N) : rotDynVec1 N g E i =
    dilationOp N (-betaAngle E) * dynVec1 g i * dilationOp N (betaAngle E) := by rw [rotDynVec1]
/-- Rotated second dynamical vector `\bar A_{2i}` (`\eqref{bKA}`). -/
noncomputable def rotDynVec2 (N : ℕ) (g E : ℝ) (i : Fin N) : Op N :=
  dilationOp N (-betaAngle E) * dynVec2 g i * dilationOp N (betaAngle E)
/-- Unfolding lemma for `rotDynVec2`. -/
theorem rotDynVec2_def (N : ℕ) (g E : ℝ) (i : Fin N) : rotDynVec2 N g E i =
    dilationOp N (-betaAngle E) * dynVec2 g i * dilationOp N (betaAngle E) := by rw [rotDynVec2]
/-- Rotated third dynamical vector `\bar \Gamma_i = \Gamma_i` (`\eqref{bKA}`). -/
noncomputable def rotDynGamma (N : ℕ) (g : ℝ) (i : Fin N) : Op N := dynGamma g i
/-- Unfolding lemma for `rotDynGamma`. -/
theorem rotDynGamma_def (N : ℕ) (g : ℝ) (i : Fin N) :
    rotDynGamma N g i = dynGamma g i := by rw [rotDynGamma]
/-- Indexed rotated dynamical vector `\bar A_{\alpha i}` (`\bar A_1, \bar A_2, -\Gamma`). -/
noncomputable def rotDynVec (N : ℕ) (g E : ℝ) (α : Fin 3) (i : Fin N) : Op N :=
  ![rotDynVec1 N g E i, rotDynVec2 N g E i, -rotDynGamma N g i] α
/-- Unfolding lemma for `rotDynVec`. -/
theorem rotDynVec_def (N : ℕ) (g E : ℝ) (α : Fin 3) (i : Fin N) : rotDynVec N g E α i =
    ![rotDynVec1 N g E i, rotDynVec2 N g E i, -rotDynGamma N g i] α := by rw [rotDynVec]
/-- First component `rotDynVec N g E 0 i = rotDynVec1 N g E i`. -/
@[simp] theorem rotDynVec_zero (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynVec N g E 0 i = rotDynVec1 N g E i := by rw [rotDynVec_def]; rfl
/-- Second component `rotDynVec N g E 1 i = rotDynVec2 N g E i`. -/
@[simp] theorem rotDynVec_one (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynVec N g E 1 i = rotDynVec2 N g E i := by rw [rotDynVec_def]; rfl
/-- Third component `rotDynVec N g E 2 i = -rotDynGamma N g i`. -/
@[simp] theorem rotDynVec_two (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynVec N g E 2 i = -rotDynGamma N g i := by rw [rotDynVec_def]; rfl
/-- Rotated squared sum `\bar{\mathcal{L}}^2` (`dynCoul-archiv-final.tex:911`). -/
noncomputable def rotDynGenSqOp (N : ℕ) (g E : ℝ) : Op N :=
  ∑ a : Fin (N + 3), ∑ b ∈ Finset.univ.filter (fun b : Fin (N + 3) ↦ a < b),
    (dynMetric N a * dynMetric N b) • (rotDynGen N g E a b * rotDynGen N g E a b)
/-- Unfolding lemma for `rotDynGenSqOp`. -/
theorem rotDynGenSqOp_def (N : ℕ) (g E : ℝ) : rotDynGenSqOp N g E = ∑ a : Fin (N + 3),
    ∑ b ∈ Finset.univ.filter (fun b : Fin (N + 3) ↦ a < b),
      (dynMetric N a * dynMetric N b) • (rotDynGen N g E a b * rotDynGen N g E a b) := by
  rw [rotDynGenSqOp]

/-- Dilation invariance `U(-\beta) S_{ij} U(\beta) = S_{ij}` (`\eqref{bgenL}`). -/
theorem dilationOp_conj_exchangeMatOp (N : ℕ) (β g : ℝ) (i j : Fin N) :
    dilationOp N (-β) * exchangeMatOp g i j * dilationOp N β = exchangeMatOp g i j := by
  rw [exchangeMatOp_def]; split_ifs
  · simp only [dilationOp_conj_add, mul_one, dilationOp_neg_mul, dilationOp_conj_smul,
      Finset.mul_sum, Finset.sum_mul, dilationOp_conj_swapOp]
  · rw [dilationOp_conj_smul, dilationOp_conj_swapOp]
/-- Dilation invariance `U(-\beta) S U(\beta) = S`. -/
theorem dilationOp_conj_exchangeSumOp (N : ℕ) (β g : ℝ) :
    dilationOp N (-β) * exchangeSumOp N g * dilationOp N β = exchangeSumOp N g := by
  simp only [exchangeSumOp_def, dilationOp_conj_smul, Finset.mul_sum, Finset.sum_mul,
    dilationOp_conj_swapOp]
/-- Dilation invariance `U(-\beta) L_{ij} U(\beta) = L_{ij}` (`\eqref{bKA}`). -/
theorem dilationOp_conj_dunklAngMomOp (N : ℕ) (β g : ℝ) (i j : Fin N) :
    dilationOp N (-β) * dunklAngMomOp g i j * dilationOp N β = dunklAngMomOp g i j := by
  have h (a b : Fin N) := dilationOp_conj_scale_cancel β (dilationOp_conj_coordOp N β a)
    (dilationOp_conj_dunklMomOp N β g b)
  rw [dunklAngMomOp_def, dilationOp_conj_sub, h, h]
/-- Dilation invariance `U(-\beta) \Gamma_i U(\beta) = \Gamma_i` (`\eqref{bKA}`). -/
theorem dilationOp_conj_dynGamma (N : ℕ) (β g : ℝ) (i : Fin N) :
    dilationOp N (-β) * dynGamma g i * dilationOp N β = dynGamma g i := by
  rw [dynGamma_def, dilationOp_conj_scale_cancel β (dilationOp_conj_radOp _ _)
    (dilationOp_conj_dunklMomOp _ _ _ _)]
/-- Conjugation representation `\bar A_{\alpha i} = U(-\beta) A_{\alpha i} U(\beta)`. -/
theorem rotDynVec_eq_conj (N : ℕ) (g E : ℝ) (α : Fin 3) (i : Fin N) : rotDynVec N g E α i =
    dilationOp N (-betaAngle E) * dynVec g α i * dilationOp N (betaAngle E) := by
  fin_cases α <;> [simp [rotDynVec1_def]; simp [rotDynVec2_def];
    simp [rotDynGamma_def, mul_neg, neg_mul, dilationOp_conj_dynGamma]]
/-- Invariance `\bar{\mathcal{L}}_{ij} = L_{ij}` (`dynCoul-archiv-final.tex:892`). -/
theorem rotDynGen_inl_inl (N : ℕ) (g E : ℝ) (i j : Fin N) :
    rotDynGen N g E (Fin.castAdd 3 i) (Fin.castAdd 3 j) = dunklAngMomOp g i j := by
  rw [rotDynGen_def, dynGen_castAdd_castAdd, dilationOp_conj_dunklAngMomOp]
/-- Invariance `\bar{\mathcal{L}}_{i,N+3} = \Gamma_i` (`dynCoul-archiv-final.tex:896`). -/
theorem rotDynGen_inl_last (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynGen N g E (Fin.castAdd 3 i) (Fin.natAdd N 2) = dynGamma g i := by
  simp [rotDynGen_def, dilationOp_conj_dynGamma]
/-- Invariance `\bar{\mathcal{L}}_{N+1,N+2} = K_3` (`dynCoul-archiv-final.tex:894`). -/
theorem rotDynGen_N1_N2 (N : ℕ) (g E : ℝ) :
    rotDynGen N g E (Fin.natAdd N 0) (Fin.natAdd N 1) = confGen3 N := by
  simp [rotDynGen_def, dilationOp_conj_confGen3]
private theorem dilationOp_conj_dynStruct (N : ℕ) (β g : ℝ) (a b : Fin (N + 3)) :
    dilationOp N (-β) * dynStruct N g a b * dilationOp N β = dynStruct N g a b := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    [simp [dilationOp_conj_exchangeMatOp]; simp; simp;
     (simp only [dynStruct_natAdd_natAdd]; split_ifs <;> simp [dilationOp_neg_mul])]
/-- Rotated `\mathcal{H}_g so(N+1,2)` bracket (repaired `\eqref{comLLgen'}`). -/
theorem commOp_rotDynGen (N : ℕ) (g E : ℝ) (a b c d : Fin (N + 3)) :
    commOp (rotDynGen N g E a b) (rotDynGen N g E c d) = Complex.I • (
      rotDynGen N g E a c * dynStruct N g d b + rotDynGen N g E b d * dynStruct N g c a -
      rotDynGen N g E a d * dynStruct N g c b - rotDynGen N g E b c * dynStruct N g d a) := by
  simp only [rotDynGen_def, dilationOp_conj_commOp, commOp_dynGen, dilationOp_conj_smul,
    dilationOp_conj_sub, dilationOp_conj_add, dilationOp_conj_mul, dilationOp_conj_dynStruct]
/-- Invariance of the squared generator sum `\bar{\mathcal{L}}^2 = \mathcal{L}^2`. -/
theorem rotDynGenSq_eq (N : ℕ) (g E : ℝ) : rotDynGenSqOp N g E = dynGenSqOp N g := by
  have hconj : rotDynGenSqOp N g E =
      dilationOp N (-betaAngle E) * dynGenSqOp N g * dilationOp N (betaAngle E) := by
    simp only [rotDynGenSqOp_def, dynGenSqOp_def, Finset.mul_sum, Finset.sum_mul,
      dilationOp_conj_smul, dilationOp_conj_mul, rotDynGen_def]
  rw [hconj, dynGenSqOp_eq, neg_mul]
  simp only [dilationOp_conj_sub, mul_neg, neg_mul, dilationOp_conj_mul,
    dilationOp_conj_exchangeSumOp, dilationOp_conj_smul, mul_one, dilationOp_neg_mul]

/-- Hyperbolic exponential `e^{\beta} = (\sqrt{-2E})^{-1}` for `E < 0` (`\eqref{ThetaK}`). -/
theorem exp_betaAngle {E : ℝ} (hE : E < 0) : Real.exp (betaAngle E) = (Real.sqrt (-2 * E))⁻¹ := by
  rw [← Real.cosh_add_sinh, cosh_betaAngle hE, sinh_betaAngle hE, inv_eq_one_div]
  have hne : Real.sqrt (-2 * E) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp; ring
/-- Hyperbolic exponential `e^{-\beta} = \sqrt{-2E}` for `E < 0` (`\eqref{ThetaK}`). -/
theorem exp_neg_betaAngle {E : ℝ} (hE : E < 0) :
    Real.exp (-betaAngle E) = Real.sqrt (-2 * E) := by
  rw [← Real.cosh_sub_sinh, cosh_betaAngle hE, sinh_betaAngle hE]
  have hne : Real.sqrt (-(2 * E)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp; rw [Real.sq_sqrt (by linarith)]; ring
private theorem rotDynVec_eq_aux (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N)
    (K : Op N) (s : ℂ) (hK : dilationOp N (-betaAngle E) * K * dilationOp N (betaAngle E) =
      ((Real.sqrt (-2 * E))⁻¹ : ℂ) • (radOp N * ((1 / 2 : ℂ) • momSqOp N g + s • 1))) :
    dilationOp N (-betaAngle E) * (coordOp i * radInvOp N * K - confGen3 N * dunklMomOp g i) *
        dilationOp N (betaAngle E) =
      ((Real.sqrt (-2 * E))⁻¹ : ℂ) • (coordOp i * ((1 / 2 : ℂ) • momSqOp N g + s • 1) -
        (radOp N * radMomOp N) * dunklMomOp g i) := by
  rw [dilationOp_conj_sub, dilationOp_conj_mul,
    dilationOp_conj_scale_cancel (betaAngle E) (dilationOp_conj_coordOp _ _ _)
      (dilationOp_conj_radInvOp _ _), hK, mul_smul_comm,
    ← mul_assoc (coordOp i * radInvOp N) (radOp N), mul_assoc (coordOp i) (radInvOp N) (radOp N),
    radInvOp_mul_radOp, mul_one, dilationOp_conj_mul, dilationOp_conj_confGen3,
    dilationOp_conj_dunklMomOp, mul_smul_comm, exp_betaAngle hE, confGen3_eq_radOp_mul_radMomOp,
    Complex.ofReal_inv, smul_sub]
/-- Explicit `\bar A_{1i} = (\sqrt{-2E})^{-1}(x_i(\pi^2/2 + E) - r p_r \pi_i)` (repaired
`\eqref{bA}`). -/
theorem rotDynVec1_eq (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N) :
    rotDynVec1 N g E i = ((Real.sqrt (-2 * E))⁻¹ : ℂ) •
      (coordOp i * ((1 / 2 : ℂ) • momSqOp N g + (E : ℂ) • 1) -
        (radOp N * radMomOp N) * dunklMomOp g i) := by
  rw [rotDynVec1_def, dynVec1_def]; exact rotDynVec_eq_aux N g hE i (confGen2 N g) (E : ℂ)
    (by rw [← rotConfGen2_def, rotConfGen2_eq N g hE])
/-- Explicit `\bar A_{2i} = (\sqrt{-2E})^{-1}(x_i(\pi^2/2 - E) - r p_r \pi_i)` (repaired
`\eqref{bA}`). -/
theorem rotDynVec2_eq (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N) :
    rotDynVec2 N g E i = ((Real.sqrt (-2 * E))⁻¹ : ℂ) •
      (coordOp i * ((1 / 2 : ℂ) • momSqOp N g - (E : ℂ) • 1) -
        (radOp N * radMomOp N) * dunklMomOp g i) := by
  have hs := rotDynVec_eq_aux N g hE i (confGen1 N g) (-(E : ℂ))
    (by rw [← rotConfGen1_def, rotConfGen1_eq N g hE, sub_eq_add_neg, ← neg_smul])
  rw [← dynVec2_def, ← rotDynVec2_def, neg_smul, ← sub_eq_add_neg] at hs; exact hs

/-- Symmetry `[\Theta_E, L_{ij}] = 0` (`\eqref{symTheta}`, `dynCoul-archiv-final.tex:938`). -/
theorem commOp_equidistHam_dunklAngMomOp (N : ℕ) (g E : ℝ) (i j : Fin N) :
    commOp (equidistHam N g E) (dunklAngMomOp g i j) = 0 := by
  rw [equidistHam_eq_comb, commOp_add_left, commOp_smul_left, commOp_smul_left,
    commOp_antisymm (confGen1 N g), ← confGen_zero N g, commOp_dunklAngMomOp_confGen,
    commOp_antisymm (confGen2 N g), ← confGen_one N g, commOp_dunklAngMomOp_confGen]; simp
/-- Bracket `[\bar K_1, \bar A_{1i}] = 0`. -/
theorem commOp_rotConfGen1_rotDynVec1 (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotConfGen1 N g E) (rotDynVec1 N g E i) = 0 := by
  rw [rotConfGen1_def, rotDynVec1_def, dilationOp_conj_commOp, commOp_confGen1_dynVec1]; simp
/-- Symmetry `[\Theta_E, \bar A_{1i}] = 0` for `E < 0` (`\eqref{symTheta}`). -/
theorem commOp_equidistHam_rotDynVec1 (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N) :
    commOp (equidistHam N g E) (rotDynVec1 N g E i) = 0 := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, commOp_smul_left, commOp_rotConfGen1_rotDynVec1,
    smul_zero]

/-- Rotated raising operator `\bar A_{+i} = \bar A_{2i} + i (-\Gamma_i)` (`\eqref{Apm'}`). -/
noncomputable def rotDynPlus (N : ℕ) (g E : ℝ) (i : Fin N) : Op N :=
  rotDynVec2 N g E i + Complex.I • (-dynGamma g i)
/-- Unfolding lemma for `rotDynPlus`. -/
theorem rotDynPlus_def (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynPlus N g E i = rotDynVec2 N g E i + Complex.I • (-dynGamma g i) := by rw [rotDynPlus]
/-- Rotated lowering operator `\bar A_{-i} = \bar A_{2i} - i (-\Gamma_i)` (`\eqref{Apm'}`). -/
noncomputable def rotDynMinus (N : ℕ) (g E : ℝ) (i : Fin N) : Op N :=
  rotDynVec2 N g E i - Complex.I • (-dynGamma g i)
/-- Unfolding lemma for `rotDynMinus`. -/
theorem rotDynMinus_def (N : ℕ) (g E : ℝ) (i : Fin N) :
    rotDynMinus N g E i = rotDynVec2 N g E i - Complex.I • (-dynGamma g i) := by rw [rotDynMinus]
private theorem commOp_rotConfGen1_rotDynVec2 (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotConfGen1 N g E) (rotDynVec2 N g E i) = (-Complex.I) • dynGamma g i := by
  rw [rotConfGen1_def, rotDynVec2_def, dilationOp_conj_commOp, commOp_confGen1_dynVec2,
    dilationOp_conj_smul, dilationOp_conj_dynGamma]
private theorem commOp_rotConfGen1_dynGamma (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotConfGen1 N g E) (dynGamma g i) = Complex.I • rotDynVec2 N g E i := by
  rw [rotConfGen1_def, ← dilationOp_conj_dynGamma N (betaAngle E) g i, dilationOp_conj_commOp,
    commOp_confGen1_dynGamma, dilationOp_conj_smul, ← rotDynVec2_def]
/-- Ladder relation `[\bar K_1, \bar A_{+i}] = \bar A_{+i}` (`\eqref{Apm'}`). -/
theorem commOp_rotConfGen1_rotDynPlus (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotConfGen1 N g E) (rotDynPlus N g E i) = rotDynPlus N g E i := by
  rw [rotDynPlus_def, commOp_add_right, commOp_rotConfGen1_rotDynVec2, commOp_smul_right,
    commOp_neg_right, commOp_rotConfGen1_dynGamma, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul]; module
/-- Ladder relation `[\bar K_1, \bar A_{-i}] = -\bar A_{-i}` (`\eqref{Apm'}`). -/
theorem commOp_rotConfGen1_rotDynMinus (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotConfGen1 N g E) (rotDynMinus N g E i) = -rotDynMinus N g E i := by
  rw [rotDynMinus_def, commOp_sub_right, commOp_rotConfGen1_rotDynVec2, commOp_smul_right,
    commOp_neg_right, commOp_rotConfGen1_dynGamma, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul]; module
/-- Ladder commutator `[\bar A_{+i}, \bar A_{-i}] = -2 \bar K_1 S_{ii}` (`\eqref{Apm'}`). -/
theorem commOp_rotDynPlus_rotDynMinus (N : ℕ) (g E : ℝ) (i : Fin N) :
    commOp (rotDynPlus N g E i) (rotDynMinus N g E i) =
      (-2 : ℂ) • (rotConfGen1 N g E * exchangeMatOp g i i) := by
  have h1 : commOp (rotDynVec2 N g E i) (Complex.I • (-dynGamma g i)) =
      rotConfGen1 N g E * exchangeMatOp g i i := by
    rw [commOp_smul_right, commOp_neg_right, rotDynVec2_def,
      ← dilationOp_conj_dynGamma N (betaAngle E) g i, dilationOp_conj_commOp,
      commOp_dynVec2_dynGamma, dilationOp_conj_smul, dilationOp_conj_mul,
      dilationOp_conj_exchangeMatOp, ← rotConfGen1_def, smul_neg, smul_smul, Complex.I_mul_I,
      neg_smul, neg_neg, one_smul]
  rw [rotDynPlus_def, rotDynMinus_def, commOp_add_left, commOp_sub_right, commOp_sub_right,
    commOp_self, zero_sub, commOp_self, sub_zero,
    commOp_antisymm (Complex.I • (-dynGamma g i)) (rotDynVec2 N g E i), h1, ← neg_add,
    ← two_smul ℂ, ← neg_smul]
/-- Ladder relation `[\Theta_E, \bar A_{+i}] = \sqrt{-2E} \bar A_{+i}` (`\eqref{comThetaApm}`). -/
theorem commOp_equidistHam_rotDynPlus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N) :
    commOp (equidistHam N g E) (rotDynPlus N g E i) =
      (Real.sqrt (-2 * E) : ℂ) • rotDynPlus N g E i := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, commOp_smul_left, commOp_rotConfGen1_rotDynPlus]
/-- Ladder relation `[\Theta_E, \bar A_{-i}] = -\sqrt{-2E} \bar A_{-i}` (`\eqref{comThetaApm}`). -/
theorem commOp_equidistHam_rotDynMinus (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0) (i : Fin N) :
    commOp (equidistHam N g E) (rotDynMinus N g E i) =
      -((Real.sqrt (-2 * E) : ℂ) • rotDynMinus N g E i) := by
  rw [equidistHam_eq_sqrt_mul_rotConfGen1 N g hE, commOp_smul_left, commOp_rotConfGen1_rotDynMinus,
    smul_neg]

end

end Papers.arxiv_2603_21325
