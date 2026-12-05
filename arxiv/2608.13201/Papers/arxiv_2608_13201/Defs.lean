module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Data.Matrix.EntropicTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Preliminaries, Canonical Carriers, and Sinkhorn Plan Foundations

Foundational carriers and structural results for `arXiv:2608.13201v1` under standard Lean axioms.

## Main declarations
- `VecMat`, `ParamSpace`, `vecEquiv`, `frobInner`, `frobNormSq`, `frobNorm`, `prodCoupling`,
  `negEntropy`, `entropicOTObj`, `gibbsKernel`, `IsSinkhornPlan`, `sinkhornPlan`.
- `gaugeSubspace`, `tangentSubspace`, `vecGaugeSubspace`, `vecTangentSubspace`, `tangentProj`,
  `gaugeProj`, `paramCost`, `paramCostCLM`, `featureCLM`, `condOp`, `rowScaleCLM`,
  `invRowScaleCLM`, `paramCondOp`, `weightedCrossEntropy`, `crossEntropy`, `iotPenalizedObj`,
  `cleanedFeature`, `cleanedGram`, `gaugeKernel`, `IsFullRankOffGauge`.

## Source correspondence
- `sections/preliminaries.tex` (1–66) and `sections/t1_identifiability.tex` (35–56, 101–120).
-/
public section
namespace Papers.arxiv_2608_13201
open Matrix
open scoped InnerProductSpace
local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ
variable {L F K : ℕ} {C C' : Mat K} {a b : Fin K → ℝ} {ε ε' c : ℝ} {π : Mat K}
  {Φ : Fin F → Mat K} {v : EuclideanSpace ℝ (Fin F)}
/-- Canonical Euclidean space of vectorized `K × K` real matrices indexed by `Fin K × Fin K`. -/
abbrev VecMat (K : ℕ) : Type := EuclideanSpace ℝ (Fin K × Fin K)
/-- Canonical Euclidean space of `F`-dimensional feature parameters. -/
abbrev ParamSpace (F : ℕ) : Type := EuclideanSpace ℝ (Fin F)
/-- Linear equivalence between `K × K` real matrices and Euclidean `Fin K × Fin K` vectors. -/
noncomputable def vecEquiv (K : ℕ) : Mat K ≃ₗ[ℝ] VecMat K :=
  { toFun := fun M ↦ WithLp.toLp 2 (Function.uncurry M), invFun := fun x i j ↦ x.ofLp (i, j)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Frobenius inner product of two `K × K` real matrices via Euclidean vectorization. -/
noncomputable def frobInner (A B : Mat K) : ℝ := ⟪vecEquiv K A, vecEquiv K B⟫_ℝ
/-- Squared Frobenius norm of a `K × K` real matrix. -/
noncomputable def frobNormSq (A : Mat K) : ℝ := ‖vecEquiv K A‖ ^ 2
/-- Frobenius norm of a `K × K` real matrix. -/
noncomputable def frobNorm (A : Mat K) : ℝ := ‖vecEquiv K A‖
section FrobAPI
variable (K) (A B : Mat K) (x : VecMat K)
@[simp, grind =] theorem vecEquiv_apply (p) : vecEquiv K A p = A p.1 p.2 := by rfl
@[simp, grind =] theorem vecEquiv_symm_apply (i j) : (vecEquiv K).symm x i j = x (i, j) := by rfl
variable {K}
theorem frobInner_def : frobInner A B = ⟪vecEquiv K A, vecEquiv K B⟫_ℝ := by rfl
theorem frobInner_eq_sum : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp [frobInner_def, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]
theorem frobInner_eq_trace : frobInner A B = (Aᵀ * B).trace := by
  rw [frobInner_eq_sum, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply]
theorem frobInner_comm : frobInner A B = frobInner B A := by simp [frobInner_def, real_inner_comm]
theorem frobNormSq_def : frobNormSq A = ‖vecEquiv K A‖ ^ 2 := by rfl
theorem frobNorm_def : frobNorm A = ‖vecEquiv K A‖ := by rfl
@[simp, grind =] theorem sq_frobNorm : frobNorm A ^ 2 = frobNormSq A := by rfl
theorem frobInner_self_eq_frobNormSq : frobInner A A = frobNormSq A := by
  rw [frobInner_def, frobNormSq_def, real_inner_self_eq_norm_sq]
theorem frobNormSq_eq_sum : frobNormSq A = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← frobInner_self_eq_frobNormSq, frobInner_eq_sum]; simp [sq]
theorem frobNormSq_nonneg : 0 ≤ frobNormSq A := by rw [frobNormSq_def]; positivity
theorem frobNorm_nonneg : 0 ≤ frobNorm A := by rw [frobNorm_def]; exact norm_nonneg _
theorem frobNorm_add_le : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  simpa [frobNorm_def, map_add] using norm_add_le (vecEquiv K A) (vecEquiv K B)
theorem abs_frobInner_le_frobNorm_mul : |frobInner A B| ≤ frobNorm A * frobNorm B := by
  rw [frobInner_def, frobNorm_def, frobNorm_def]; exact abs_real_inner_le_norm _ _
end FrobAPI
@[simp, grind =] theorem frobNormSq_eq_zero_iff {A : Mat K} : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_def, sq_eq_zero_iff, norm_eq_zero, map_eq_zero_iff _ (vecEquiv K).injective]
@[simp, grind =] theorem frobNorm_eq_zero_iff {A : Mat K} : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, norm_eq_zero, map_eq_zero_iff _ (vecEquiv K).injective]
/-- Strictly positive probability marginal on `Fin K`. -/
def IsPositiveMarginal (a : Fin K → ℝ) : Prop := (∀ i, 0 < a i) ∧ ∑ i, a i = 1
/-- Pair of strictly positive probability marginals on `Fin K`. -/
def IsPositiveMarginalPair (a b : Fin K → ℝ) : Prop := IsPositiveMarginal a ∧ IsPositiveMarginal b
/-- Minimum entry of a vector on `Fin K`, guarded to `0` when `K = 0`. -/
def vecMin (a : Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then Finset.univ.inf' h a else 0
theorem vecMin_def (a : Fin K → ℝ) : vecMin a =
    if h : (Finset.univ : Finset (Fin K)).Nonempty then Finset.univ.inf' h a else 0 := by rfl
/-- Maximum entry of a vector on `Fin K`, guarded to `0` when `K = 0`. -/
def vecMax (a : Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then Finset.univ.sup' h a else 0
theorem vecMax_def (a : Fin K → ℝ) : vecMax a =
    if h : (Finset.univ : Finset (Fin K)).Nonempty then Finset.univ.sup' h a else 0 := by rfl
theorem le_vecMin_iff [NeZero K] : c ≤ vecMin a ↔ ∀ i, c ≤ a i := by
  simp [vecMin_def, Finset.univ_nonempty, Finset.le_inf'_iff]
theorem vecMax_le_iff [NeZero K] : vecMax a ≤ c ↔ ∀ i, a i ≤ c := by
  simp [vecMax_def, Finset.univ_nonempty, Finset.sup'_le_iff]
theorem vecMin_le (a : Fin K → ℝ) (i : Fin K) : vecMin a ≤ a i := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos i)⟩; exact (le_vecMin_iff.mp le_rfl) i
theorem le_vecMax (a : Fin K → ℝ) (i : Fin K) : a i ≤ vecMax a := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos i)⟩; exact (vecMax_le_iff.mp le_rfl) i
@[simp, grind =] theorem isPositiveMarginal_iff :
    IsPositiveMarginal a ↔ (∀ i, 0 < a i) ∧ ∑ i, a i = 1 := by rfl
@[simp, grind =] theorem isPositiveMarginalPair_iff :
    IsPositiveMarginalPair a b ↔ IsPositiveMarginal a ∧ IsPositiveMarginal b := by rfl
theorem IsPositiveMarginal.pos_K (ha : IsPositiveMarginal a) : 0 < K :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact absurd ha.2 (by simp)
theorem IsPositiveMarginal.neZero_K (ha : IsPositiveMarginal a) : NeZero K := ⟨ha.pos_K.ne'⟩
theorem IsPositiveMarginal.le_one (ha : IsPositiveMarginal a) (i : Fin K) : a i ≤ 1 := by
  rw [← ha.2]; exact Finset.single_le_sum (fun j _ ↦ (ha.1 j).le) (Finset.mem_univ i)
theorem IsPositiveMarginal.vecMin_pos (ha : IsPositiveMarginal a) : 0 < vecMin a := by
  have := ha.neZero_K; simp [vecMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, ha.1]
theorem IsPositiveMarginalPair.pos_K (h : IsPositiveMarginalPair a b) : 0 < K := h.1.pos_K
theorem IsPositiveMarginalPair.neZero_K (h : IsPositiveMarginalPair a b) : NeZero K :=
  h.1.neZero_K
theorem IsPositiveMarginalPair.sum_eq (h : IsPositiveMarginalPair a b) : ∑ i, a i = ∑ j, b j :=
  h.1.2.trans h.2.2.symm
/-- Minimum entry of a `K × K` matrix, guarded to `0` when `K = 0`. -/
def matMin (M : Mat K) : ℝ := if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty then
    Finset.univ.inf' h (fun p ↦ M p.1 p.2) else 0
theorem matMin_def (M : Mat K) : matMin M = if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty
    then Finset.univ.inf' h (fun p ↦ M p.1 p.2) else 0 := by rfl
/-- Maximum entry of a `K × K` matrix, guarded to `0` when `K = 0`. -/
def matMax (M : Mat K) : ℝ := if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty then
    Finset.univ.sup' h (fun p ↦ M p.1 p.2) else 0
theorem matMax_def (M : Mat K) : matMax M = if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty
    then Finset.univ.sup' h (fun p ↦ M p.1 p.2) else 0 := by rfl
/-- Minimum entry `π_min` of a coupling matrix. -/
abbrev planMin (π : Mat K) : ℝ := matMin π
/-- Maximum entry `π_max` of a coupling matrix. -/
abbrev planMax (π : Mat K) : ℝ := matMax π
/-- Entrywise oscillation `max_{i,j} C_{ij} - min_{i,j} C_{ij}` of a cost matrix. -/
def costOsc (C : Mat K) : ℝ := matMax C - matMin C
theorem costOsc_def (C : Mat K) : costOsc C = matMax C - matMin C := by rfl
theorem le_matMin_iff [NeZero K] {M : Mat K} : c ≤ matMin M ↔ ∀ i j, c ≤ M i j := by
  simp [matMin_def, Finset.univ_nonempty, Finset.le_inf'_iff]
theorem matMax_le_iff [NeZero K] {M : Mat K} : matMax M ≤ c ↔ ∀ i j, M i j ≤ c := by
  simp [matMax_def, Finset.univ_nonempty, Finset.sup'_le_iff]
theorem matMin_le (M : Mat K) (i j : Fin K) : matMin M ≤ M i j := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos i)⟩; exact (le_matMin_iff.mp le_rfl) i j
theorem le_matMax (M : Mat K) (i j : Fin K) : M i j ≤ matMax M := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos i)⟩; exact (matMax_le_iff.mp le_rfl) i j
theorem costOsc_nonneg (C : Mat K) : 0 ≤ costOsc C := by
  rcases eq_or_ne K 0 with rfl | hK; · simp [costOsc_def, matMax_def, matMin_def]
  have : NeZero K := ⟨hK⟩; exact sub_nonneg.mpr ((matMin_le C 0 0).trans (le_matMax C 0 0))
section PolytopeDefs
variable (a b)
theorem isCompact_transportPolytope : IsCompact (Matrix.transportPolytope a b) := by
  have heq : Matrix.transportPolytope a b = {π | (∀ i j, 0 ≤ π i j) ∧ HasMarginals π a b} := by
    ext π; exact Matrix.mem_transportPolytope
  rw [heq]; exact isCompact_setOf_nonneg_hasMarginals a b
theorem convex_transportPolytope : Convex ℝ (Matrix.transportPolytope a b) := by
  have heq : Matrix.transportPolytope a b = {π | (∀ i j, 0 ≤ π i j) ∧ HasMarginals π a b} := by
    ext π; exact Matrix.mem_transportPolytope
  rw [heq]; exact convex_setOf_nonneg_hasMarginals a b
/-- Independent product coupling `(i, j) ↦ a i * b j`. -/
def prodCoupling : Mat K := fun i j ↦ a i * b j
theorem prodCoupling_def : prodCoupling a b = fun i j ↦ a i * b j := by rfl
@[simp, grind =] theorem prodCoupling_apply (i j) : prodCoupling a b i j = a i * b j := by rfl
end PolytopeDefs
theorem prodCoupling_mem_transportPolytope (hab : IsPositiveMarginalPair a b) :
    prodCoupling a b ∈ Matrix.transportPolytope a b := by
  rw [Matrix.mem_transportPolytope, hasMarginals_def]
  exact ⟨fun i j ↦ mul_nonneg (hab.1.1 i).le (hab.2.1 j).le,
    ⟨fun i ↦ by simp [← Finset.mul_sum, hab.2.2], fun j ↦ by simp [← Finset.sum_mul, hab.1.2]⟩⟩
theorem nonempty_transportPolytope (hab : IsPositiveMarginalPair a b) :
    (Matrix.transportPolytope a b).Nonempty :=
      ⟨prodCoupling a b, prodCoupling_mem_transportPolytope hab⟩
theorem entry_le_left (hπ : π ∈ Matrix.transportPolytope a b) (i j : Fin K) : π i j ≤ a i := by
  obtain ⟨h0, hm⟩ := Matrix.mem_transportPolytope.mp hπ; exact (hm.apply_le h0 i j).1
theorem entry_le_right (hπ : π ∈ Matrix.transportPolytope a b) (i j : Fin K) : π i j ≤ b j := by
  obtain ⟨h0, hm⟩ := Matrix.mem_transportPolytope.mp hπ; exact (hm.apply_le h0 i j).2
theorem entry_le_one (hab : IsPositiveMarginalPair a b)
    (hπ : π ∈ Matrix.transportPolytope a b) (i j : Fin K) : π i j ≤ 1 :=
  (entry_le_left hπ i j).trans (hab.1.le_one i)
theorem sum_sum_eq_one (hab : IsPositiveMarginalPair a b)
    (hπ : π ∈ Matrix.transportPolytope a b) : ∑ i, ∑ j, π i j = 1 :=
  (Matrix.mem_transportPolytope.mp hπ).2.sum_sum_eq.trans hab.1.2
/-- Negative Shannon entropy `∑_{i,j} π_{ij} log π_{ij}` with `0 log 0 = 0`. -/
noncomputable def negEntropy (π : Mat K) : ℝ := ∑ i, ∑ j, π i j * Real.log (π i j)
theorem negEntropy_def (π : Mat K) : negEntropy π = ∑ i, ∑ j, π i j * Real.log (π i j) := by rfl
section EntropicOTDefs
variable (C ε π)
/-- Entropic optimal transport objective `⟨C, π⟩_F + ε ∑_{i,j} π_{ij} log π_{ij}`. -/
noncomputable def entropicOTObj : ℝ := frobInner C π + ε * negEntropy π
theorem entropicOTObj_def : entropicOTObj C ε π = frobInner C π + ε * negEntropy π := by rfl
/-- Entrywise Gibbs kernel `exp(-C_{ij} / ε)`. -/
noncomputable def gibbsKernel : Mat K := fun i j ↦ Real.exp (-C i j / ε)
theorem gibbsKernel_def : gibbsKernel C ε = fun i j ↦ Real.exp (-C i j / ε) := by rfl
@[simp, grind =] theorem gibbsKernel_apply (i j) : gibbsKernel C ε i j = Real.exp (-C i j / ε) :=
  by rfl
theorem gibbsKernel_pos (i j) : 0 < gibbsKernel C ε i j := gibbsKernel_apply C ε i j ▸
  Real.exp_pos _
end EntropicOTDefs
theorem continuous_negEntropy : Continuous (negEntropy (K := K)) := by
  convert continuous_relEntropy (Matrix.of fun (_ _ : Fin K) ↦ (1 : ℝ)) using 1
  ext q; simp [negEntropy_def, relEntropy_def]
theorem continuous_entropicOTObj (C : Mat K) (ε : ℝ) : Continuous (entropicOTObj C ε) := by
  have h : entropicOTObj C ε = fun q ↦ (∑ i, ∑ j, C i j * q i j) + ε * negEntropy q := by
    ext q; rw [entropicOTObj_def, frobInner_eq_sum]
  rw [h]; have := continuous_negEntropy (K := K); fun_prop
/-- KKT characterization of a Sinkhorn plan for cost `C`, marginals `(a, b)`, and `ε`. -/
def IsSinkhornPlan (C : Mat K) (a b : Fin K → ℝ) (ε : ℝ) (π : Mat K) : Prop :=
  π ∈ Matrix.transportPolytope a b ∧ (∀ i j, 0 < π i j) ∧
    ∃ α β : Fin K → ℝ, ∀ i j, C i j + ε * Real.log (π i j) + α i + β j = 0
@[simp, grind =] theorem isSinkhornPlan_iff :
    IsSinkhornPlan C a b ε π ↔ π ∈ Matrix.transportPolytope a b ∧ (∀ i j, 0 < π i j) ∧
      ∃ α β : Fin K → ℝ, ∀ i j, C i j + ε * Real.log (π i j) + α i + β j = 0 := by rfl
theorem isSinkhornPlan_iff_isDiagonalScaling (hε : 0 < ε) :
    IsSinkhornPlan C a b ε π ↔ HasMarginals π a b ∧ ∃ u v : Fin K → ℝ,
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling π (gibbsKernel C ε) u v := by
  have hε0 : ε ≠ 0 := hε.ne'; rw [isSinkhornPlan_iff, Matrix.mem_transportPolytope]; constructor
  · rintro ⟨⟨_, hmarg⟩, hpos, α, β, hkkt⟩
    refine ⟨hmarg, fun i ↦ Real.exp (-α i / ε), fun j ↦ Real.exp (-β j / ε),
      fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _,
      (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_⟩
    have hlog : Real.log (π i j) = -α i / ε + (-C i j / ε) + (-β j / ε) := by
      have h := hkkt i j; field_simp; linarith
    rw [gibbsKernel_apply, ← Real.exp_add, ← Real.exp_add, ← hlog, Real.exp_log (hpos i j)]
  · rintro ⟨hmarg, u, v, hu, hv, hscale⟩
    have hpos : ∀ i j, 0 < π i j := hscale.pos (gibbsKernel_pos C ε) hu hv
    refine ⟨⟨fun i j ↦ (hpos i j).le, hmarg⟩, hpos, fun i ↦ -ε * Real.log (u i),
      fun j ↦ -ε * Real.log (v j), fun i j ↦ ?_⟩
    have hlog : Real.log (π i j) = Real.log (u i) + (-C i j / ε) + Real.log (v j) := by
      rw [(isDiagonalScaling_def _ _ _ _).1 hscale i j,
        Real.log_mul (mul_ne_zero (hu i).ne' (gibbsKernel_pos C ε i j).ne') (hv j).ne',
        Real.log_mul (hu i).ne' (gibbsKernel_pos C ε i j).ne', gibbsKernel_apply, Real.log_exp]
    rw [hlog]; field_simp; ring
theorem exists_isSinkhornPlan (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    ∃ q : Mat K, IsSinkhornPlan C a b ε q := by
  obtain ⟨u, v, hu, hv, hua, hvb⟩ :=
    exists_sinkhorn_scaling (gibbsKernel_pos C ε) hab.1.1 hab.2.1 hab.sum_eq
  have hs : IsDiagonalScaling (fun i j ↦ u i * gibbsKernel C ε i j * v j) (gibbsKernel C ε) u v :=
    (isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl
  exact ⟨_, (isSinkhornPlan_iff_isDiagonalScaling hε).2
    ⟨hs.hasMarginals a b hua hvb, u, v, hu, hv, hs⟩⟩
theorem isSinkhornPlan_unique (hε : 0 < ε) {π' : Mat K} (hπ : IsSinkhornPlan C a b ε π)
    (hπ' : IsSinkhornPlan C a b ε π') : π = π' := by
  obtain ⟨hm, u, v, hu, hv, hs⟩ := (isSinkhornPlan_iff_isDiagonalScaling hε).1 hπ
  obtain ⟨hm', u', v', hu', hv', hs'⟩ := (isSinkhornPlan_iff_isDiagonalScaling hε).1 hπ'
  exact hs.eq_of_hasMarginals hs' (gibbsKernel_pos C ε) hu hv hu' hv' hm hm'
private theorem entropicOTObj_eq_mul_relEntropy (C : Mat K) (hε : ε ≠ 0) (q : Mat K) :
    entropicOTObj C ε q = ε * relEntropy q (gibbsKernel C ε) := by
  simp only [entropicOTObj_def, frobInner_eq_sum, negEntropy_def, relEntropy_def,
    gibbsKernel_apply, Real.log_exp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by field_simp; ring
theorem entropicOTObj_sub_of_isSinkhornPlan (hε : 0 < ε) {q : Mat K}
    (hπ : IsSinkhornPlan C a b ε π) (hq : HasMarginals q a b) :
    entropicOTObj C ε q - entropicOTObj C ε π = ε * relEntropy q π := by
  obtain ⟨hm, u, v, hu, hv, hs⟩ := (isSinkhornPlan_iff_isDiagonalScaling hε).1 hπ
  rw [entropicOTObj_eq_mul_relEntropy C hε.ne' q, entropicOTObj_eq_mul_relEntropy C hε.ne' π,
    hs.relEntropy_eq_relEntropy_add (fun i j ↦ (gibbsKernel_pos C ε i j).ne')
      (fun i ↦ (hu i).ne') (fun j ↦ (hv j).ne') hm hq]; ring
theorem isMinOn_entropicOTObj_of_isSinkhornPlan (hε : 0 < ε) (hπ : IsSinkhornPlan C a b ε π) :
    IsMinOn (entropicOTObj C ε) (Matrix.transportPolytope a b) π := fun q hq ↦ by
  change entropicOTObj C ε π ≤ entropicOTObj C ε q
  obtain ⟨hq0, hqm⟩ := Matrix.mem_transportPolytope.mp hq
  obtain ⟨hπmem, hπpos, _⟩ := isSinkhornPlan_iff.mp hπ
  have hmass := hqm.sum_sum_eq.trans (Matrix.mem_transportPolytope.mp hπmem).2.sum_sum_eq.symm
  linarith [entropicOTObj_sub_of_isSinkhornPlan hε hπ hqm,
    mul_nonneg hε.le (relEntropy_nonneg hq0 hπpos hmass)]
theorem eq_of_isSinkhornPlan_of_isMinOn_entropicOTObj (hε : 0 < ε) {q : Mat K}
    (hπ : IsSinkhornPlan C a b ε π) (hq_mem : q ∈ Matrix.transportPolytope a b)
    (hq_min : IsMinOn (entropicOTObj C ε) (Matrix.transportPolytope a b) q) : q = π := by
  obtain ⟨hq0, hqm⟩ := Matrix.mem_transportPolytope.mp hq_mem
  obtain ⟨hπmem, hπpos, _⟩ := isSinkhornPlan_iff.mp hπ
  have hle : entropicOTObj C ε q ≤ entropicOTObj C ε π := hq_min hπmem
  have hmass := hqm.sum_sum_eq.trans (Matrix.mem_transportPolytope.mp hπmem).2.sum_sum_eq.symm
  refine (relEntropy_eq_zero_iff hq0 hπpos hmass).mp ?_
  nlinarith [entropicOTObj_sub_of_isSinkhornPlan hε hπ hqm, relEntropy_nonneg hq0 hπpos hmass]
/-- Unique entropic OT Sinkhorn plan `π(C, a, b, ε)`, guarded to `prodCoupling a b`. -/
noncomputable def sinkhornPlan (C : Mat K) (a b : Fin K → ℝ) (ε : ℝ) : Mat K :=
  @dite _ (IsPositiveMarginalPair a b ∧ 0 < ε) (Classical.propDecidable _)
    (fun h ↦ (exists_isSinkhornPlan C h.1 h.2).choose) (fun _ ↦ prodCoupling a b)
theorem sinkhornPlan_def (C : Mat K) (a b : Fin K → ℝ) (ε : ℝ) : sinkhornPlan C a b ε =
    @dite _ (IsPositiveMarginalPair a b ∧ 0 < ε) (Classical.propDecidable _)
      (fun h ↦ (exists_isSinkhornPlan C h.1 h.2).choose) (fun _ ↦ prodCoupling a b) := by rfl
theorem isSinkhornPlan_sinkhornPlan (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    IsSinkhornPlan C a b ε (sinkhornPlan C a b ε) := by
  classical rw [sinkhornPlan_def]; split_ifs with h
  exacts [(exists_isSinkhornPlan C h.1 h.2).choose_spec, (h ⟨hab, hε⟩).elim]
theorem sinkhornPlan_mem_transportPolytope (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (ε : ℝ) : sinkhornPlan C a b ε ∈ Matrix.transportPolytope a b := by
  classical rw [sinkhornPlan_def]; split_ifs with h
  exacts [(isSinkhornPlan_iff.mp (exists_isSinkhornPlan C h.1 h.2).choose_spec).1,
    prodCoupling_mem_transportPolytope hab]
theorem sinkhornPlan_hasMarginals (C : Mat K) (hab : IsPositiveMarginalPair a b) (ε : ℝ) :
    HasMarginals (sinkhornPlan C a b ε) a b :=
  (Matrix.mem_transportPolytope.mp (sinkhornPlan_mem_transportPolytope C hab ε)).2
theorem sinkhornPlan_pos (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (i j : Fin K) : 0 < sinkhornPlan C a b ε i j :=
  (isSinkhornPlan_iff.mp (isSinkhornPlan_sinkhornPlan C hab hε)).2.1 i j
theorem planMin_sinkhornPlan_pos (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    0 < planMin (sinkhornPlan C a b ε) := by have := hab.neZero_K; simp [planMin, matMin_def,
      Finset.univ_nonempty, Finset.lt_inf'_iff, sinkhornPlan_pos C hab hε]
theorem eq_sinkhornPlan_of_isSinkhornPlan (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hπ : IsSinkhornPlan C a b ε π) : π = sinkhornPlan C a b ε :=
  isSinkhornPlan_unique hε hπ (isSinkhornPlan_sinkhornPlan C hab hε)
theorem isMinOn_entropicOTObj_sinkhornPlan (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) :
    IsMinOn (entropicOTObj C ε) (Matrix.transportPolytope a b) (sinkhornPlan C a b ε) :=
  isMinOn_entropicOTObj_of_isSinkhornPlan hε (isSinkhornPlan_sinkhornPlan C hab hε)
theorem sinkhorn_mul_scaling_gauge {P Kmat : Mat K} {u w : Fin K → ℝ} (hc : c ≠ 0) :
    IsDiagonalScaling P Kmat (fun i ↦ c * u i) (fun j ↦ c⁻¹ * w j) ↔
      IsDiagonalScaling P Kmat u w := by
  simp only [isDiagonalScaling_def]; refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩ <;>
    linear_combination (norm := (field_simp; ring)) h i j
/-- Additive row-and-column gauge subspace `𝒢 = {C | ∃ α β, C_{ij} = α_i + β_j}`. -/
def gaugeSubspace (K : ℕ) : Submodule ℝ (Mat K) where
  carrier := {M | ∃ α β : Fin K → ℝ, ∀ i j, M i j = α i + β j}
  zero_mem' := ⟨0, 0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨α, β, h1⟩ ⟨α', β', h2⟩ ↦ ⟨α + α', β + β', fun i j ↦ by
    simp only [Matrix.add_apply, Pi.add_apply, h1 i j, h2 i j]; ring⟩
  smul_mem' := fun r _ ⟨α, β, h⟩ ↦ ⟨r • α, r • β, fun i j ↦ by simp [h i j, mul_add]⟩
@[simp, grind =] theorem mem_gaugeSubspace_iff :
    C ∈ gaugeSubspace K ↔ ∃ α β : Fin K → ℝ, ∀ i j, C i j = α i + β j := by rfl
/-- Zero-row-and-column-sum tangent subspace `𝒯 = {X | HasMarginals X 0 0}`. -/
def tangentSubspace (K : ℕ) : Submodule ℝ (Mat K) where
  carrier := {X | HasMarginals X 0 0}
  zero_mem' := (hasMarginals_def _ _ _).2 ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' hX hY := by simpa using hX.add hY
  smul_mem' r _ hX := by simpa using hX.smul r
@[simp, grind =] theorem mem_tangentSubspace_iff {X : Mat K} :
    X ∈ tangentSubspace K ↔ HasMarginals X 0 0 := by rfl
/-- Vectorized gauge subspace `vec(𝒢) ⊆ VecMat K`. -/
noncomputable def vecGaugeSubspace (K : ℕ) : Submodule ℝ (VecMat K) :=
  (gaugeSubspace K).map (vecEquiv K).toLinearMap
theorem vecGaugeSubspace_def (K : ℕ) :
    vecGaugeSubspace K = (gaugeSubspace K).map (vecEquiv K).toLinearMap := by rfl
@[simp, grind =] theorem mem_vecGaugeSubspace_iff {x : VecMat K} :
    x ∈ vecGaugeSubspace K ↔ (vecEquiv K).symm x ∈ gaugeSubspace K := by
  rw [vecGaugeSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨M, hM, hMx⟩ ↦ by simpa [← hMx] using hM,
    fun hx ↦ ⟨(vecEquiv K).symm x, hx, (vecEquiv K).apply_symm_apply x⟩⟩
/-- Vectorized tangent subspace `vec(𝒯) ⊆ VecMat K`. -/
noncomputable def vecTangentSubspace (K : ℕ) : Submodule ℝ (VecMat K) :=
  (tangentSubspace K).map (vecEquiv K).toLinearMap
theorem vecTangentSubspace_def (K : ℕ) :
    vecTangentSubspace K = (tangentSubspace K).map (vecEquiv K).toLinearMap := by rfl
@[simp, grind =] theorem mem_vecTangentSubspace_iff {x : VecMat K} :
    x ∈ vecTangentSubspace K ↔ (vecEquiv K).symm x ∈ tangentSubspace K := by
  rw [vecTangentSubspace_def, Submodule.mem_map]
  exact ⟨fun ⟨M, hM, hMx⟩ ↦ by simpa [← hMx] using hM,
    fun hx ↦ ⟨(vecEquiv K).symm x, hx, (vecEquiv K).apply_symm_apply x⟩⟩
/-- Double-centering projection onto `tangentSubspace K`. -/
noncomputable def tangentProj (C : Mat K) : Mat K := fun i j ↦ C i j - (∑ j', C i j') / (K : ℝ) -
    (∑ i', C i' j) / (K : ℝ) + (∑ i', ∑ j', C i' j') / ((K : ℝ) * (K : ℝ))
theorem tangentProj_def (C : Mat K) : tangentProj C = fun i j ↦ C i j - (∑ j', C i j') / (K : ℝ) -
    (∑ i', C i' j) / (K : ℝ) + (∑ i', ∑ j', C i' j') / ((K : ℝ) * (K : ℝ)) := by rfl
@[simp, grind =] theorem tangentProj_apply (C : Mat K) (i j) :
    tangentProj C i j = C i j - (∑ j', C i j') / (K : ℝ) - (∑ i', C i' j) / (K : ℝ) +
      (∑ i', ∑ j', C i' j') / ((K : ℝ) * (K : ℝ)) := by rfl
section GaugeProjAPI
variable (C)
/-- Orthogonal gauge projection `C - tangentProj C` onto `gaugeSubspace K`. -/
noncomputable def gaugeProj : Mat K := C - tangentProj C
theorem gaugeProj_def : gaugeProj C = C - tangentProj C := by rfl
@[simp, grind =] theorem gaugeProj_apply (i j) : gaugeProj C i j = C i j - tangentProj C i j :=
  by rfl
@[simp, grind =] theorem gaugeProj_add_tangentProj : gaugeProj C + tangentProj C = C := by
  rw [gaugeProj_def, sub_add_cancel]
theorem gaugeProj_mem_gaugeSubspace : gaugeProj C ∈ gaugeSubspace K := mem_gaugeSubspace_iff.mpr
  ⟨fun i ↦ (∑ j', C i j') / (K : ℝ) - (∑ i', ∑ j', C i' j') / ((K : ℝ) * (K : ℝ)),
    fun j ↦ (∑ i', C i' j) / (K : ℝ), fun i j ↦ by simp [tangentProj_apply]; ring⟩
end GaugeProjAPI
/-- Double-centering as an `ℝ`-linear endomorphism of `K × K` matrices. -/
noncomputable def tangentProjLM (K : ℕ) : Mat K →ₗ[ℝ] Mat K where
  toFun := tangentProj
  map_add' _ _ := by
    ext; simp only [tangentProj_apply, Matrix.add_apply, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [tangentProj_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]; ring
/-- Gauge projection as an `ℝ`-linear endomorphism of `K × K` matrices. -/
noncomputable def gaugeProjLM (K : ℕ) : Mat K →ₗ[ℝ] Mat K := LinearMap.id - tangentProjLM K
section ProjLMAPI
variable (K C)
@[simp, grind =] theorem tangentProjLM_apply : tangentProjLM K C = tangentProj C := by rfl
@[simp, grind =] theorem gaugeProjLM_apply : gaugeProjLM K C = gaugeProj C := by rfl
end ProjLMAPI
theorem tangentProj_mem_tangentSubspace [NeZero K] (C : Mat K) :
    tangentProj C ∈ tangentSubspace K := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hrow (M : Mat K) (i : Fin K) : ∑ j, tangentProj M i j = 0 := by
    have hc : ∑ x, (∑ i', M i' x) / (K : ℝ) = (∑ i', ∑ x, M i' x) / (K : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
    simp only [tangentProj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]; field_simp; ring
  have htr (i j : Fin K) : tangentProj C i j = tangentProj Cᵀ j i := by
    simp only [tangentProj_apply, transpose_apply]; rw [Finset.sum_comm]; ring
  exact (hasMarginals_def _ _ _).2 ⟨hrow C, fun j ↦ by simp_rw [htr _ j]; exact hrow Cᵀ j⟩
theorem frobInner_eq_zero_of_mem_gauge_of_mem_tangent {G T : Mat K} (hG : G ∈ gaugeSubspace K)
    (hT : T ∈ tangentSubspace K) : frobInner G T = 0 := by
  obtain ⟨α, β, hαβ⟩ := mem_gaugeSubspace_iff.mp hG; rw [frobInner_comm, frobInner_eq_sum]
  simpa [hαβ] using (mem_tangentSubspace_iff.mp hT).sum_sum_mul_add α β
private theorem gaugeSubspace_inf_tangentSubspace : gaugeSubspace K ⊓ tangentSubspace K = ⊥ := by
  rw [eq_bot_iff]; rintro X ⟨hG, hT⟩; exact (Submodule.mem_bot ℝ).mpr (frobNormSq_eq_zero_iff.mp
    (frobInner_self_eq_frobNormSq X ▸ frobInner_eq_zero_of_mem_gauge_of_mem_tangent hG hT))
@[simp, grind =] theorem tangentProj_eq_zero_iff [NeZero K] :
    tangentProj C = 0 ↔ C ∈ gaugeSubspace K := by
  refine ⟨fun h0 ↦ ?_, fun hC ↦ ?_⟩
  · rw [← gaugeProj_add_tangentProj C, h0, add_zero]; exact gaugeProj_mem_gaugeSubspace C
  · have hmem : tangentProj C ∈ gaugeSubspace K ⊓ tangentSubspace K :=
      ⟨by simpa [gaugeProj_def] using Submodule.sub_mem _ hC (gaugeProj_mem_gaugeSubspace C),
        tangentProj_mem_tangentSubspace C⟩
    rwa [gaugeSubspace_inf_tangentSubspace, Submodule.mem_bot] at hmem
theorem tangentProj_eq_self_of_mem [NeZero K] {T : Mat K} (hT : T ∈ tangentSubspace K) :
    tangentProj T = T := by
  have hmem : gaugeProj T ∈ gaugeSubspace K ⊓ tangentSubspace K := ⟨gaugeProj_mem_gaugeSubspace T,
    by rw [gaugeProj_def]; exact Submodule.sub_mem _ hT (tangentProj_mem_tangentSubspace T)⟩
  rw [gaugeSubspace_inf_tangentSubspace, Submodule.mem_bot, gaugeProj_def, sub_eq_zero] at hmem
  exact hmem.symm
theorem vecTangentSubspace_eq_orthogonal (K : ℕ) [NeZero K] :
    vecTangentSubspace K = (vecGaugeSubspace K)ᗮ := by
  ext x; rw [Submodule.mem_orthogonal]; refine ⟨fun hx y hy ↦ ?_, fun horth ↦ ?_⟩
  · simpa [frobInner_def] using frobInner_eq_zero_of_mem_gauge_of_mem_tangent
      (mem_vecGaugeSubspace_iff.mp hy) (mem_vecTangentSubspace_iff.mp hx)
  · let M := (vecEquiv K).symm x; have hinner := horth (vecEquiv K (gaugeProj M))
      (by simpa [mem_vecGaugeSubspace_iff] using gaugeProj_mem_gaugeSubspace M)
    have hx : x = vecEquiv K (gaugeProj M) + vecEquiv K (tangentProj M) := by
      rw [← map_add, gaugeProj_add_tangentProj, (vecEquiv K).apply_symm_apply]
    have hgt : ⟪vecEquiv K (gaugeProj M), vecEquiv K (tangentProj M)⟫_ℝ = 0 :=
      frobInner_def _ _ ▸ frobInner_eq_zero_of_mem_gauge_of_mem_tangent
        (gaugeProj_mem_gaugeSubspace M) (tangentProj_mem_tangentSubspace M)
    rw [hx, inner_add_right, hgt, add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at hinner; rw [hx, hinner, zero_add, vecTangentSubspace_def]
    exact Submodule.mem_map_of_mem (tangentProj_mem_tangentSubspace M)
section ProjIdem
variable [NeZero K] (C)
@[simp, grind =] theorem tangentProj_idem : tangentProj (tangentProj C) = tangentProj C :=
  tangentProj_eq_self_of_mem (tangentProj_mem_tangentSubspace C)
@[simp, grind =] theorem gaugeProj_idem : gaugeProj (gaugeProj C) = gaugeProj C := by
  rw [gaugeProj_def, tangentProj_eq_zero_iff.mpr (gaugeProj_mem_gaugeSubspace C), sub_zero]
theorem starProjection_vecTangentSubspace_vecEquiv :
    (vecTangentSubspace K).starProjection (vecEquiv K C) = vecEquiv K (tangentProj C) := by
  have hT : vecEquiv K (tangentProj C) ∈ vecTangentSubspace K :=
    vecTangentSubspace_def K ▸ Submodule.mem_map_of_mem (tangentProj_mem_tangentSubspace C)
  have hG : vecEquiv K (gaugeProj C) ∈ (vecTangentSubspace K)ᗮ := by
    rw [vecTangentSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal, vecGaugeSubspace_def]
    exact Submodule.mem_map_of_mem (gaugeProj_mem_gaugeSubspace C)
  rw [← gaugeProj_add_tangentProj C, map_add, map_add,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hG,
    Submodule.starProjection_eq_self_iff.mpr hT, zero_add, gaugeProj_add_tangentProj]
theorem frobNormSq_eq_gaugeProj_add_tangentProj :
    frobNormSq C = frobNormSq (gaugeProj C) + frobNormSq (tangentProj C) := by
  have horth : ⟪vecEquiv K (gaugeProj C), vecEquiv K (tangentProj C)⟫_ℝ = 0 :=
    frobInner_def _ _ ▸ frobInner_eq_zero_of_mem_gauge_of_mem_tangent
      (gaugeProj_mem_gaugeSubspace C) (tangentProj_mem_tangentSubspace C)
  rw [← gaugeProj_add_tangentProj C, frobNormSq_def, map_add, norm_add_sq_real, horth,
    mul_zero, add_zero, gaugeProj_add_tangentProj, ← frobNormSq_def, ← frobNormSq_def]
theorem frobNorm_tangentProj_le : frobNorm (tangentProj C) ≤ frobNorm C :=
  nonneg_le_nonneg_of_sq_le_sq (frobNorm_nonneg C) (by
    simp only [← sq, sq_frobNorm, frobNormSq_eq_gaugeProj_add_tangentProj C]
    linarith [frobNormSq_nonneg (gaugeProj C)])
end ProjIdem
private def gaugeParamLM (K : ℕ) : ((Fin K → ℝ) × (Fin K → ℝ)) →ₗ[ℝ] Mat K where
  toFun p i j := p.1 i + p.2 j
  map_add' _ _ := by ext; exact add_add_add_comm _ _ _ _
  map_smul' r p := by ext i j; exact (mul_add r (p.1 i) (p.2 j)).symm
theorem finrank_gaugeSubspace (K : ℕ) [NeZero K] :
    Module.finrank ℝ (gaugeSubspace K) = 2 * K - 1 := by
  have hrange : LinearMap.range (gaugeParamLM K) = gaugeSubspace K := by
    ext M; simp only [LinearMap.mem_range, Prod.exists, mem_gaugeSubspace_iff]
    exact ⟨fun ⟨x, y, h⟩ ↦ ⟨x, y, fun i j ↦ h ▸ rfl⟩,
      fun ⟨x, y, h⟩ ↦ ⟨x, y, funext fun i ↦ funext fun j ↦ (h i j).symm⟩⟩
  let kerEquiv : ℝ ≃ₗ[ℝ] LinearMap.ker (gaugeParamLM K) :=
    { toFun := fun r ↦ ⟨(fun _ ↦ r, fun _ ↦ -r), by ext; exact add_neg_cancel r⟩
      invFun := fun w ↦ w.1.1 0, left_inv := fun _ ↦ rfl
      map_add' := fun x y ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ neg_add x y))
      map_smul' := fun r x ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ (mul_neg r x).symm))
      right_inv := fun ⟨⟨α, β⟩, hker⟩ ↦ by
        have h0 : ∀ i j, α i + β j = 0 := fun i j ↦ congr_fun (congr_fun hker i) j
        exact Subtype.ext (Prod.ext (funext fun i ↦ by linarith [h0 i 0, h0 0 0])
          (funext fun j ↦ by linarith [h0 0 j])) }
  have hrn := LinearMap.finrank_range_add_finrank_ker (gaugeParamLM K)
  rw [hrange, ← kerEquiv.finrank_eq, Module.finrank_self, Module.finrank_prod,
    Module.finrank_fin_fun] at hrn; omega
theorem finrank_vecGaugeSubspace (K : ℕ) [NeZero K] :
    Module.finrank ℝ (vecGaugeSubspace K) = 2 * K - 1 := by rw [vecGaugeSubspace_def,
      (Submodule.equivMapOfInjective _ (vecEquiv K).injective (gaugeSubspace K)).symm.finrank_eq,
      finrank_gaugeSubspace]
theorem finrank_vecTangentSubspace (K : ℕ) [NeZero K] :
    Module.finrank ℝ (vecTangentSubspace K) = (K - 1) ^ 2 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (vecGaugeSubspace K)
  rw [← vecTangentSubspace_eq_orthogonal, finrank_vecGaugeSubspace, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin] at horth
  have hK : 1 ≤ K := Nat.pos_of_neZero K; have h2K : 1 ≤ 2 * K := by omega
  zify [hK, h2K] at horth ⊢; nlinarith
theorem finrank_tangentSubspace (K : ℕ) [NeZero K] :
    Module.finrank ℝ (tangentSubspace K) = (K - 1) ^ 2 := by
  rw [← (Submodule.equivMapOfInjective _ (vecEquiv K).injective
    (tangentSubspace K)).symm.finrank_eq, ← vecTangentSubspace_def, finrank_vecTangentSubspace]
theorem sinkhornPlan_add_gauge (C : Mat K) {G : Mat K} (hG : G ∈ gaugeSubspace K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    sinkhornPlan (C + G) a b ε = sinkhornPlan C a b ε := by
  symm; apply eq_sinkhornPlan_of_isSinkhornPlan hab hε
  obtain ⟨hmem, hpos, α, β, hkkt⟩ := isSinkhornPlan_iff.mp (isSinkhornPlan_sinkhornPlan C hab hε)
  obtain ⟨u, w, huw⟩ := mem_gaugeSubspace_iff.mp hG
  exact isSinkhornPlan_iff.mpr ⟨hmem, hpos, α - u, β - w, fun i j ↦ by
    simp only [Matrix.add_apply, Pi.sub_apply]; linarith [hkkt i j, huw i j]⟩
theorem sinkhornPlan_eq_iff_sub_mem_gaugeSubspace
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    sinkhornPlan C a b ε = sinkhornPlan C' a b ε ↔ C - C' ∈ gaugeSubspace K := by
  refine ⟨fun heq ↦ ?_, fun hsub ↦ by simpa using sinkhornPlan_add_gauge C' hsub hab hε⟩
  obtain ⟨_, _, α, β, hkkt⟩ := isSinkhornPlan_iff.mp (isSinkhornPlan_sinkhornPlan C hab hε)
  obtain ⟨_, _, α', β', hkkt'⟩ := isSinkhornPlan_iff.mp (isSinkhornPlan_sinkhornPlan C' hab hε)
  rw [← heq] at hkkt'; exact mem_gaugeSubspace_iff.mpr ⟨α' - α, β' - β, fun i j ↦ by
    simp only [Matrix.sub_apply, Pi.sub_apply]; linarith [hkkt i j, hkkt' i j]⟩
theorem sinkhornPlan_smul (C : Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (hc : 0 < c) : sinkhornPlan (c • C) a b (c * ε) = sinkhornPlan C a b ε := by
  symm; apply eq_sinkhornPlan_of_isSinkhornPlan hab (mul_pos hc hε)
  obtain ⟨hmem, hpos, α, β, hkkt⟩ := isSinkhornPlan_iff.mp (isSinkhornPlan_sinkhornPlan C hab hε)
  refine isSinkhornPlan_iff.mpr ⟨hmem, hpos, c • α, c • β, fun i j ↦ ?_⟩
  have h := congr_arg (c * ·) (hkkt i j)
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_zero] at h ⊢; linarith
theorem sinkhornPlan_eq_sinkhornPlan_iff_inv_smul_sub
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hε' : 0 < ε') :
    sinkhornPlan C a b ε = sinkhornPlan C' a b ε' ↔ ε⁻¹ • C - ε'⁻¹ • C' ∈ gaugeSubspace K := by
  have h (M : Mat K) {t : ℝ} (ht : 0 < t) : sinkhornPlan M a b t = sinkhornPlan (t⁻¹ • M) a b 1 :=
    by simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using
      sinkhornPlan_smul (t⁻¹ • M) hab zero_lt_one ht
  rw [h C hε, h C' hε']; exact sinkhornPlan_eq_iff_sub_mem_gaugeSubspace hab zero_lt_one
/-- Feature-parameterized cost matrix `C_θ(i, j) = -∑_k θ_k Φ_k(i, j)`. -/
def paramCost (Φ : Fin F → Mat K) (θ : ParamSpace F) : Mat K := fun i j ↦ -∑ k, θ k * Φ k i j
/-- Continuous linear map `θ ↦ paramCost Φ θ`. -/
noncomputable def paramCostCLM (Φ : Fin F → Mat K) : ParamSpace F →L[ℝ] Mat K :=
  LinearMap.toContinuousLinearMap
    { toFun := paramCost Φ
      map_add' := fun _ _ ↦ by ext; simp [paramCost, add_mul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by ext; simp [paramCost, mul_assoc, ← Finset.mul_sum] }
/-- Vectorized feature operator `Φ : ParamSpace F →L[ℝ] VecMat K`. -/
noncomputable def featureCLM (Φ : Fin F → Mat K) : ParamSpace F →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ vecEquiv K (∑ k, θ k • Φ k)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
section FeatureMapAPI
variable (Φ) (θ : ParamSpace F)
theorem paramCost_def : paramCost Φ θ = fun i j ↦ -∑ k, θ k * Φ k i j := by rfl
@[simp, grind =] theorem paramCost_apply (i j) : paramCost Φ θ i j = -∑ k, θ k * Φ k i j := by rfl
theorem paramCost_eq_neg_sum : paramCost Φ θ = -∑ k, θ k • Φ k := by ext; simp [Matrix.sum_apply]
@[simp, grind =] theorem paramCostCLM_apply : paramCostCLM Φ θ = paramCost Φ θ := by rfl
@[simp, grind =] theorem featureCLM_apply : featureCLM Φ θ = vecEquiv K (∑ k, θ k • Φ k) := by rfl
theorem vecEquiv_paramCost : vecEquiv K (paramCost Φ θ) = -featureCLM Φ θ := by
  rw [paramCost_eq_neg_sum, map_neg, featureCLM_apply]
end FeatureMapAPI
/-- Conditional transition operator `Q_{i → j} = π_{ij} / a_i`. -/
noncomputable def condOp (a : Fin K → ℝ) (π : Mat K) : Mat K := fun i j ↦ π i j / a i
/-- Vectorized row-scaling operator `R_a : VecMat K →L[ℝ] VecMat K` dividing row `i` by `a_i`. -/
noncomputable def rowScaleCLM (a : Fin K → ℝ) : VecMat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ x p / a p.1
      map_add' := fun _ _ ↦ by ext p; simp [add_div]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_div_assoc] }
/-- Inverse row-scaling operator `S_a : VecMat K →L[ℝ] VecMat K` multiplying row `i` by `a_i`. -/
noncomputable def invRowScaleCLM (a : Fin K → ℝ) : VecMat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 fun p ↦ a p.1 * q p
      map_add' := fun _ _ ↦ by ext p; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
section CondOpAPI
variable (a π) (x q : VecMat K)
theorem condOp_def : condOp a π = fun i j ↦ π i j / a i := by rfl
@[simp, grind =] theorem condOp_apply (i j) : condOp a π i j = π i j / a i := by rfl
@[simp, grind =] theorem rowScaleCLM_apply (p) : rowScaleCLM a x p = x p / a p.1 := by rfl
theorem rowScaleCLM_vecEquiv : rowScaleCLM a (vecEquiv K π) = vecEquiv K (condOp a π) := by
  ext p; simp
@[simp, grind =] theorem invRowScaleCLM_apply (p) : invRowScaleCLM a q p = a p.1 * q p := by rfl
end CondOpAPI
theorem condOp_inj_on_pos (ha : ∀ i, 0 < a i) :
    Function.Injective (condOp a) := fun _ _ h ↦ by
  ext i j; exact (div_left_inj₀ (ha i).ne').mp (by simpa using congr_fun (congr_fun h i) j)
theorem condOp_rowSum_eq_one (ha : ∀ i, 0 < a i) (hπ : HasMarginals π a b) (i : Fin K) :
    ∑ j, condOp a π i j = 1 := by
  simp [condOp_apply, ← Finset.sum_div, ((hasMarginals_def _ _ _).1 hπ).1 i, (ha i).ne']
/-- Feature-parameterized conditional transition operator `Q_θ(a, b, ε)`. -/
noncomputable def paramCondOp (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F)
    (ε : ℝ) : Mat K := condOp a (sinkhornPlan (paramCost Φ θ) a b ε)
theorem paramCondOp_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ) :
    paramCondOp Φ a b θ ε = condOp a (sinkhornPlan (paramCost Φ θ) a b ε) := by rfl
@[simp, grind =] theorem paramCondOp_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (i j) :
    paramCondOp Φ a b θ ε i j = sinkhornPlan (paramCost Φ θ) a b ε i j / a i := by rfl
/-- Row-weighted cross-entropy `-∑_i ρ_i ∑_j Qhat_{ij} log Q_{ij}`. -/
noncomputable def weightedCrossEntropy (ρ : Fin K → ℝ) (Qhat Q : Mat K) : ℝ :=
  -∑ i, ρ i * ∑ j, Qhat i j * Real.log (Q i j)
theorem weightedCrossEntropy_def (ρ : Fin K → ℝ) (Qhat Q : Mat K) :
    weightedCrossEntropy ρ Qhat Q = -∑ i, ρ i * ∑ j, Qhat i j * Real.log (Q i j) := by rfl
/-- Equal-row-weight operator cross-entropy `-∑_i ∑_j Qhat_{ij} log Q_{ij}`. -/
noncomputable def crossEntropy (Qhat Q : Mat K) : ℝ := weightedCrossEntropy (fun _ ↦ 1) Qhat Q
theorem crossEntropy_def (Qhat Q : Mat K) : crossEntropy Qhat Q =
    -∑ i, ∑ j, Qhat i j * Real.log (Q i j) := by simp [crossEntropy, weightedCrossEntropy_def]
/-- `ℓ₁`-penalized multi-marginal inverse optimal transport cross-entropy objective. -/
noncomputable def iotPenalizedObj (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (Qhat : Fin L → Mat K) (ε lam : ℝ) (θ : ParamSpace F) : ℝ :=
  (∑ l, crossEntropy (Qhat l) (paramCondOp Φ (a l) (b l) θ ε)) + lam * ∑ k, |θ k|
theorem iotPenalizedObj_def (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ) (Qhat : Fin L → Mat K)
    (ε lam : ℝ) (θ : ParamSpace F) : iotPenalizedObj Φ a b Qhat ε lam θ =
      (∑ l, crossEntropy (Qhat l) (paramCondOp Φ (a l) (b l) θ ε)) + lam * ∑ k, |θ k| := by rfl
section GramAPI
variable (Φ)
/-- Gauge-cleaned `k`-th feature matrix `tangentProj (Φ k)`. -/
noncomputable def cleanedFeature (k : Fin F) : Mat K := tangentProj (Φ k)
/-- Gauge-cleaned `F × F` feature Gram matrix `Σ_{k,k'}`. -/
noncomputable def cleanedGram : Matrix (Fin F) (Fin F) ℝ :=
  fun k k' ↦ frobInner (cleanedFeature Φ k) (cleanedFeature Φ k')
/-- Parameter-induced gauge kernel `𝒩_Φ = {v | paramCost Φ v ∈ gaugeSubspace K}`. -/
noncomputable def gaugeKernel : Submodule ℝ (ParamSpace F) :=
  (gaugeSubspace K).comap (paramCostCLM Φ).toLinearMap
/-- Off-gauge linear independence condition `𝒩_Φ = ⊥`. -/
def IsFullRankOffGauge : Prop := gaugeKernel Φ = ⊥
theorem cleanedFeature_def (k : Fin F) : cleanedFeature Φ k = tangentProj (Φ k) := by rfl
@[simp, grind =] theorem cleanedFeature_apply (k : Fin F) (i j) :
    cleanedFeature Φ k i j = tangentProj (Φ k) i j := by rfl
theorem cleanedGram_def :
    cleanedGram Φ = fun k k' ↦ frobInner (cleanedFeature Φ k) (cleanedFeature Φ k') := by rfl
@[simp, grind =] theorem cleanedGram_apply (k k') :
    cleanedGram Φ k k' = frobInner (cleanedFeature Φ k) (cleanedFeature Φ k') := by rfl
theorem gaugeKernel_def :
    gaugeKernel Φ = (gaugeSubspace K).comap (paramCostCLM Φ).toLinearMap := by rfl
theorem cleanedGram_isSymm : (cleanedGram Φ).IsSymm := by
  ext k k'; simp [transpose_apply, frobInner_comm]
private theorem cleanedGram_toEuclideanLin_apply (w : ParamSpace F) (k : Fin F) :
    (cleanedGram Φ).toEuclideanLin w k =
      -frobInner (cleanedFeature Φ k) (tangentProj (paramCost Φ w)) := by
  have htp : tangentProj (paramCost Φ w) = -∑ k', w k' • cleanedFeature Φ k' := by
    rw [← tangentProjLM_apply, paramCost_eq_neg_sum, map_neg, map_sum]; simp [cleanedFeature_def]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, htp, frobInner_def,
    map_neg, inner_neg_right, neg_neg, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [cleanedGram_apply, frobInner_def, map_smul, real_inner_smul_right, mul_comm]
theorem inner_cleanedGram_toEuclideanLin (w : ParamSpace F) :
    ⟪w, (cleanedGram Φ).toEuclideanLin w⟫_ℝ = frobNormSq (tangentProj (paramCost Φ w)) := by
  let X := tangentProj (paramCost Φ w)
  have hX : vecEquiv K X = -∑ k, w k • vecEquiv K (cleanedFeature Φ k) := by
    dsimp only [X]; rw [← tangentProjLM_apply, paramCost_eq_neg_sum, map_neg, map_sum, map_neg,
      map_sum]; simp [cleanedFeature_def]
  have hr : frobNormSq X = ⟪-∑ k, w k • vecEquiv K (cleanedFeature Φ k), vecEquiv K X⟫_ℝ := by
    rw [← hX, ← frobInner_def, frobInner_self_eq_frobNormSq]
  rw [hr, PiLp.inner_apply, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply,
    cleanedGram_toEuclideanLin_apply, X, real_inner_smul_left, frobInner_def, mul_comm]
private theorem dotProduct_cleanedGram_mulVec (x : Fin F → ℝ) : star x ⬝ᵥ (cleanedGram Φ *ᵥ x) =
    frobNormSq (tangentProj (paramCost Φ (WithLp.toLp 2 x))) := by
  simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
    inner_cleanedGram_toEuclideanLin Φ (WithLp.toLp 2 x)
theorem cleanedGram_posSemidef : (cleanedGram Φ).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr (cleanedGram_isSymm Φ),
    fun x ↦ (dotProduct_cleanedGram_mulVec Φ x).symm ▸ frobNormSq_nonneg _⟩
end GramAPI
@[simp, grind =] theorem mem_gaugeKernel_iff :
    v ∈ gaugeKernel Φ ↔ paramCost Φ v ∈ gaugeSubspace K := by rfl
theorem mem_gaugeKernel_iff_featureCLM :
    v ∈ gaugeKernel Φ ↔ featureCLM Φ v ∈ vecGaugeSubspace K := by
  rw [mem_gaugeKernel_iff, ← Submodule.neg_mem_iff (vecGaugeSubspace K), ← vecEquiv_paramCost,
    mem_vecGaugeSubspace_iff, (vecEquiv K).symm_apply_apply]
@[simp, grind =] theorem isFullRankOffGauge_iff : IsFullRankOffGauge Φ ↔ gaugeKernel Φ = ⊥ :=
  by rfl
theorem mem_gaugeKernel_iff_toEuclideanLin_eq_zero [NeZero K] :
    v ∈ gaugeKernel Φ ↔ (cleanedGram Φ).toEuclideanLin v = 0 := by
  rw [mem_gaugeKernel_iff, ← tangentProj_eq_zero_iff]
  refine ⟨fun h0 ↦ by ext k; simp [cleanedGram_toEuclideanLin_apply, h0, frobInner_def],
    fun h0 ↦ frobNormSq_eq_zero_iff.mp ?_⟩
  simpa [h0] using (inner_cleanedGram_toEuclideanLin Φ v).symm
theorem cleanedGram_posDef_iff [NeZero K] : (cleanedGram Φ).PosDef ↔ IsFullRankOffGauge Φ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isFullRankOffGauge_iff, Submodule.eq_bot_iff]
  refine ⟨fun ⟨_, hpos⟩ u hu ↦ ?_, fun hbot ↦ ⟨(cleanedGram_posSemidef Φ).isHermitian, ?_⟩⟩
  · by_contra hu0; have hlt := hpos (fun h : u.ofLp = 0 ↦ hu0 (WithLp.ofLp_injective 2 h))
    have h0 := tangentProj_eq_zero_iff.mpr (mem_gaugeKernel_iff.mp hu)
    rw [dotProduct_cleanedGram_mulVec, WithLp.toLp_ofLp, h0,
      frobNormSq_eq_zero_iff.mpr rfl] at hlt; exact lt_irrefl 0 hlt
  · intro x hx0; rw [dotProduct_cleanedGram_mulVec]
    refine (frobNormSq_nonneg _).lt_of_ne' fun hsq0 ↦ hx0 ?_
    simpa using congr_arg WithLp.ofLp (hbot (WithLp.toLp 2 x)
      (mem_gaugeKernel_iff.mpr (tangentProj_eq_zero_iff.mp (frobNormSq_eq_zero_iff.mp hsq0))))
theorem le_sq_sub_one_of_isFullRankOffGauge [NeZero K] (h : IsFullRankOffGauge Φ) :
    F ≤ (K - 1) ^ 2 := by
  let f : ParamSpace F →ₗ[ℝ] tangentSubspace K := LinearMap.codRestrict (tangentSubspace K)
    ((tangentProjLM K) ∘ₗ (paramCostCLM Φ).toLinearMap) fun w ↦ tangentProj_mem_tangentSubspace _
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hw0 : tangentProj (paramCost Φ w) = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp hw)
    exact (isFullRankOffGauge_iff.mp h ▸ mem_gaugeKernel_iff.mpr
      (tangentProj_eq_zero_iff.mp hw0) : w ∈ (⊥ : Submodule ℝ _))
  simpa [finrank_euclideanSpace_fin, finrank_tangentSubspace] using
    LinearMap.finrank_le_finrank_of_injective hinj
end Papers.arxiv_2608_13201
