module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Bérczi, "Evolving Ranking
   Functions for Canonical Blow-Ups in Positive Characteristic", arXiv:2602.06553 (v1),
   https://arxiv.org/abs/2602.06553v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2602_06553.Background
public import Papers.arxiv_2602_06553.Simulator

/-!
# Singularity Feature Extraction, Algebraic Bridges, Evaluation Harness, and Discretization

Formalizes Sections 4 and 5, the discretization
map $\Pi$ of Section 7.2, and the shared 4D counterexample inputs of
Section 7 of Gergely Bérczi,
*Evolving Ranking Functions for Canonical Blow-Ups in Positive Characteristic*
(`arXiv:2602.06553v1`): `projBase`, `minBaseExponentSet`, all 26 features `feat0MaxOrder` through
`feat25BoundaryMultSum`, `featureVec`, `baseInitialIdeal` and the closed-form Hilbert–Samuel
colength `feat21HilbertSamuelBase_eq_choose_sub_card`, characteristic-$p$ `MvPolynomial.pderiv`
bridges, `IsMonomialNormalized`, `stoppingIndex`, `IsHarnessBoundedDelay` and its window
equivalence, `IsOrderAligned`, `IsWeightedOrderAligned`, `discretizeInt`, `discretize`, and
polynomial presentations of `cleanLexCounterexampleInput` and `discCounterexampleInput`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_06553
open MvPolynomial

/-! ### 1. Base Projection and Minimal Base Exponent Set -/

/-- Projection of `e : Fin (n + 1) →₀ ℕ` onto the `n` base coordinates `(x_1, …, x_n)`. -/
def projBase {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ e j.castSucc
theorem projBase_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    projBase e = Finsupp.equivFunOnFinite.symm fun j ↦ e j.castSucc := (rfl)
@[simp] theorem projBase_apply {n : ℕ} (e : Fin (n + 1) →₀ ℕ) (j : Fin n) :
    projBase e j = e j.castSucc := (rfl)
@[simp] theorem projBase_zero {n : ℕ} : projBase (0 : Fin (n + 1) →₀ ℕ) = 0 := by ext j; simp
/-- When `e` has zero `z`-exponent, `(projBase e).degree` equals `expDeg e`. -/
theorem degree_projBase_of_last_eq_zero {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (hz : e (Fin.last n) = 0) : (projBase e).degree = expDeg e := by
  rw [Finsupp.degree_eq_sum, expDeg_eq_sum_univ, Fin.sum_univ_castSucc, hz, add_zero]; rfl
/-- `projBase` is injective on `baseExponentSet S` since `e (Fin.last n) = 0` on base exponents. -/
theorem projBase_eq_on_baseExponentSet {n : ℕ} {S : TaggedHypersurface n}
    {e₁ e₂ : Fin (n + 1) →₀ ℕ} (he₁ : e₁ ∈ baseExponentSet S) (he₂ : e₂ ∈ baseExponentSet S)
    (hproj : projBase e₁ = projBase e₂) : e₁ = e₂ := by
  have hz₁ := (mem_baseExponentSet_iff.mp he₁).2; have hz₂ := (mem_baseExponentSet_iff.mp he₂).2
  ext v; refine Fin.lastCases (hz₁.trans hz₂.symm) (fun j ↦ ?_) v
  simpa using Finsupp.ext_iff.mp hproj j
/-- Feature $f_0$ (`max_order`): primary order proxy $\mathrm{exc}(\mathcal{I})$. -/
def feat0MaxOrder {n : ℕ} (S : TaggedHypersurface n) : ℕ := excExponent S
theorem feat0MaxOrder_def {n : ℕ} (S : TaggedHypersurface n) : feat0MaxOrder S = excExponent S :=
  (rfl)
/-- Feature $f_1$ (`elimination_order`): minimal total degree on `baseExponentSet S`, else `0`. -/
def feat1ElimOrder {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if h : (baseExponentSet S).Nonempty then (baseExponentSet S).inf' h expDeg else 0
theorem feat1ElimOrder_def {n : ℕ} (S : TaggedHypersurface n) : feat1ElimOrder S =
    if h : (baseExponentSet S).Nonempty then (baseExponentSet S).inf' h expDeg else 0 := (rfl)
/-- Every base exponent has total degree at least `feat1ElimOrder S`. -/
theorem feat1ElimOrder_le_expDeg {n : ℕ} {S : TaggedHypersurface n} {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ baseExponentSet S) : feat1ElimOrder S ≤ expDeg e := by
  have hne : (baseExponentSet S).Nonempty := ⟨e, he⟩
  simp only [feat1ElimOrder_def, hne, ↓reduceDIte]; exact Finset.inf'_le expDeg he
/-- Set $\mathcal{M}_{\mathrm{base},\min} = \{e \in \mathcal{M}_{\mathrm{base}} : |e| = f_1\}$. -/
def minBaseExponentSet {n : ℕ} (S : TaggedHypersurface n) : Finset (Fin (n + 1) →₀ ℕ) :=
  (baseExponentSet S).filter fun e ↦ expDeg e = feat1ElimOrder S
theorem minBaseExponentSet_def {n : ℕ} (S : TaggedHypersurface n) :
    minBaseExponentSet S = (baseExponentSet S).filter fun e ↦ expDeg e = feat1ElimOrder S := (rfl)
@[simp] theorem mem_minBaseExponentSet_iff {n : ℕ} {S : TaggedHypersurface n}
    {e : Fin (n + 1) →₀ ℕ} : e ∈ minBaseExponentSet S ↔
      e ∈ baseExponentSet S ∧ expDeg e = feat1ElimOrder S := Finset.mem_filter
/-- When `baseExponentSet S` is nonempty, `minBaseExponentSet S` is nonempty. -/
theorem minBaseExponentSet_nonempty {n : ℕ} {S : TaggedHypersurface n}
    (h : (baseExponentSet S).Nonempty) : (minBaseExponentSet S).Nonempty := by
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' h expDeg
  exact ⟨e, mem_minBaseExponentSet_iff.mpr ⟨he, by simp [feat1ElimOrder_def, h, hmin.symm]⟩⟩

/-! ### 2. Singularity Features $f_2, \dots, f_{25}$, Hilbert–Samuel Colength, and `featureVec` -/

/-- Feature $f_2$ (`dim_max_locus_proxy`): count of variables absent from `initialExponentSet S`. -/
def feat2DimMaxLocus {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) ↦ ∀ e ∈ initialExponentSet S, e v = 0).card
theorem feat2DimMaxLocus_def {n : ℕ} (S : TaggedHypersurface n) : feat2DimMaxLocus S =
    (Finset.univ.filter fun v : Fin (n + 1) ↦ ∀ e ∈ initialExponentSet S, e v = 0).card := (rfl)
/-- Feature $f_3$ (`comp_max_locus_proxy`): cardinality $|\mathcal{M}_{\min}|$. -/
def feat3CompMaxLocus {n : ℕ} (S : TaggedHypersurface n) : ℕ := (initialExponentSet S).card
theorem feat3CompMaxLocus_def {n : ℕ} (S : TaggedHypersurface n) :
    feat3CompMaxLocus S = (initialExponentSet S).card := (rfl)
/-- Feature $f_4$ (`boundary_count`): count of coordinates with positive boundary multiplicity. -/
def feat4BoundaryCount {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) ↦ 0 < S.boundary v).card
theorem feat4BoundaryCount_def {n : ℕ} (S : TaggedHypersurface n) :
    feat4BoundaryCount S = (Finset.univ.filter fun v : Fin (n + 1) ↦ 0 < S.boundary v).card := (rfl)
/-- Feature $f_5$ (`shade_penalty`): mixed/oblique monomials in degree window $p \le |e| < 2p$. -/
def feat5ShadePenalty (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (S.monomials.filter fun pe ↦
    isMixedOrObliqueTag pe.1 && decide (p ≤ expDeg pe.2 ∧ expDeg pe.2 < 2 * p)).length
theorem feat5ShadePenalty_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) :
    feat5ShadePenalty p S = (S.monomials.filter fun pe ↦
      isMixedOrObliqueTag pe.1 && decide (p ≤ expDeg pe.2 ∧ expDeg pe.2 < 2 * p)).length := (rfl)
/-- Feature $f_6$ (`jacobian_vanish_flag`): `1` iff all positive exponents are `p`-divisible. -/
def feat6JacVanish (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if ∀ e ∈ exponentSet S, ∀ v : Fin (n + 1), 0 < e v → p ∣ e v then 1 else 0
theorem feat6JacVanish_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : feat6JacVanish p S =
    if ∀ e ∈ exponentSet S, ∀ v : Fin (n + 1), 0 < e v → p ∣ e v then 1 else 0 := (rfl)
/-- Feature $f_7$ (`newton_slope`): slope $f_0 / f_1$ when $z^{f_0}$ occurs, else `0`. -/
def feat7NewtonSlope {n : ℕ} (S : TaggedHypersurface n) : ℝ :=
  if Finsupp.single (Fin.last n) (feat0MaxOrder S) ∈ pureZExponentSet S then
    (if feat1ElimOrder S = 0 then (feat0MaxOrder S : ℝ)
      else (feat0MaxOrder S : ℝ) / (feat1ElimOrder S : ℝ)) else 0
theorem feat7NewtonSlope_def {n : ℕ} (S : TaggedHypersurface n) : feat7NewtonSlope S =
    if Finsupp.single (Fin.last n) (feat0MaxOrder S) ∈ pureZExponentSet S then
      (if feat1ElimOrder S = 0 then (feat0MaxOrder S : ℝ)
        else (feat0MaxOrder S : ℝ) / (feat1ElimOrder S : ℝ)) else 0 := (rfl)
/-- Feature $f_8$ (`e_order_boundary_proxy`): min boundary overlap on `initialExponentSet S`. -/
def feat8EOrderBoundary {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if h : (initialExponentSet S).Nonempty then (initialExponentSet S).inf' h
    (fun e ↦ ∑ j : Fin n, min (e j.castSucc) (S.boundary j.castSucc)) else 0
theorem feat8EOrderBoundary_def {n : ℕ} (S : TaggedHypersurface n) : feat8EOrderBoundary S =
    if h : (initialExponentSet S).Nonempty then (initialExponentSet S).inf' h
      (fun e ↦ ∑ j : Fin n, min (e j.castSucc) (S.boundary j.castSucc)) else 0 := (rfl)
/-- Feature $f_9$ (`monomial_phase`): `1` if `S` is in monomial phase, and `0` otherwise. -/
def feat9MonomialPhase {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if isMonomialPhaseBool S then 1 else 0
theorem feat9MonomialPhase_def {n : ℕ} (S : TaggedHypersurface n) :
    feat9MonomialPhase S = if isMonomialPhaseBool S then 1 else 0 := (rfl)
@[simp] theorem feat9MonomialPhase_eq_one_iff {n : ℕ} {S : TaggedHypersurface n} :
    feat9MonomialPhase S = 1 ↔ IsMonomialPhase S := by
  rw [feat9MonomialPhase_def, isMonomialPhase_def]; cases isMonomialPhaseBool S <;> simp
@[simp] theorem feat9MonomialPhase_eq_zero_iff {n : ℕ} {S : TaggedHypersurface n} :
    feat9MonomialPhase S = 0 ↔ ¬ IsMonomialPhase S := by
  rw [feat9MonomialPhase_def, isMonomialPhase_def]; cases isMonomialPhaseBool S <;> simp
/-- Feature $f_{10}$ (`inseparable_initial_flag`): `1` iff $\mathcal{M}_{\min}$ is `p`-divisible. -/
def feat10InsepInitial (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if ∀ e ∈ initialExponentSet S, ∀ v : Fin (n + 1), 0 < e v → p ∣ e v then 1 else 0
theorem feat10InsepInitial_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : feat10InsepInitial p S =
    if ∀ e ∈ initialExponentSet S, ∀ v : Fin (n + 1), 0 < e v → p ∣ e v then 1 else 0 := (rfl)
/-- Feature $f_{11}$ (`plateau_risk`): $f_0$ when $f_1 = 0$, else $1 / (1 + |f_0 - f_1|)$. -/
def feat11PlateauRisk {n : ℕ} (S : TaggedHypersurface n) : ℝ :=
  if feat1ElimOrder S = 0 then (feat0MaxOrder S : ℝ)
  else 1 / (1 + |(feat0MaxOrder S : ℝ) - (feat1ElimOrder S : ℝ)|)
theorem feat11PlateauRisk_def {n : ℕ} (S : TaggedHypersurface n) : feat11PlateauRisk S =
    if feat1ElimOrder S = 0 then (feat0MaxOrder S : ℝ)
    else 1 / (1 + |(feat0MaxOrder S : ℝ) - (feat1ElimOrder S : ℝ)|) := (rfl)
/-- Feature $f_{12}$ (`frobenius_defect`): active variables with only `p`-divisible exponents. -/
def feat12FrobeniusDefect (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) ↦
    (∃ e ∈ exponentSet S, 0 < e v) ∧ (∀ e ∈ exponentSet S, 0 < e v → p ∣ e v)).card
theorem feat12FrobeniusDefect_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) :
    feat12FrobeniusDefect p S = (Finset.univ.filter fun v : Fin (n + 1) ↦
      (∃ e ∈ exponentSet S, 0 < e v) ∧ (∀ e ∈ exponentSet S, 0 < e v → p ∣ e v)).card := (rfl)
/-- Feature $f_{13}$ (`center_complexity`): maximal `expDeg e` among pure base monomials $x_j^a$. -/
def feat13CenterComplexity {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  let pureBase := (baseExponentSet S).filter fun e ↦ isPureBaseExponent e = true
  if h : pureBase.Nonempty then pureBase.sup' h expDeg else 0
theorem feat13CenterComplexity_def {n : ℕ} (S : TaggedHypersurface n) : feat13CenterComplexity S =
    (let pureBase := (baseExponentSet S).filter fun e ↦ isPureBaseExponent e = true
     if h : pureBase.Nonempty then pureBase.sup' h expDeg else 0) := (rfl)
/-- For pure base $x_j^a$, `expDeg e` equals its unique nonzero coordinate `e j.castSucc`. -/
theorem expDeg_of_isPureBaseExponent {n : ℕ} {e : Fin (n + 1) →₀ ℕ} {j : Fin n}
    (hpure : isPureBaseExponent e = true) (hj : 0 < e j.castSucc) : expDeg e = e j.castSucc := by
  obtain ⟨hz, hcard⟩ := (isPureBaseExponent_eq_true_iff e).mp hpure
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have hmem (k : Fin n) : 0 < e k.castSucc ↔ k = j₀ := by simpa using Finset.ext_iff.mp hj₀ k
  cases (hmem j).mp hj; rw [expDeg_eq_sum_univ, Fin.sum_univ_castSucc, hz, add_zero]
  exact Finset.sum_eq_single j (fun k _ hkj ↦ Nat.eq_zero_of_not_pos ((hmem k).not.mpr hkj))
    fun hnot ↦ absurd (Finset.mem_univ j) hnot
/-- Residualized base degree $|e^{\mathrm{res}}| = \sum_{j < n} (e_j - \partial(x_j))$. -/
def residualBaseDeg {n : ℕ} (S : TaggedHypersurface n) (e : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin n, (e j.castSucc - S.boundary j.castSucc)
theorem residualBaseDeg_def {n : ℕ} (S : TaggedHypersurface n) (e : Fin (n + 1) →₀ ℕ) :
    residualBaseDeg S e = ∑ j : Fin n, (e j.castSucc - S.boundary j.castSucc) := (rfl)
/-- Boundary-aware weighted score: $|e^{\mathrm{res}}| / e_z$ (or `/ f_0` when $e_z = 0$). -/
def weightedTermScore {n : ℕ} (S : TaggedHypersurface n) (e : Fin (n + 1) →₀ ℕ) : ℝ :=
  if 0 < e (Fin.last n) then (residualBaseDeg S e : ℝ) / (e (Fin.last n) : ℝ)
  else if 0 < feat0MaxOrder S then (residualBaseDeg S e : ℝ) / (feat0MaxOrder S : ℝ) else 0
theorem weightedTermScore_def {n : ℕ} (S : TaggedHypersurface n) (e : Fin (n + 1) →₀ ℕ) :
    weightedTermScore S e = if 0 < e (Fin.last n) then
      (residualBaseDeg S e : ℝ) / (e (Fin.last n) : ℝ) else if 0 < feat0MaxOrder S then
      (residualBaseDeg S e : ℝ) / (feat0MaxOrder S : ℝ) else 0 := (rfl)
/-- Every recorded term score `weightedTermScore S e` is nonnegative. -/
theorem weightedTermScore_nonneg {n : ℕ} (S : TaggedHypersurface n) (e : Fin (n + 1) →₀ ℕ) :
    0 ≤ weightedTermScore S e := by rw [weightedTermScore_def]; split_ifs <;> positivity
/-- Feature $f_{14}$ (`weighted_order_proxy`): min `weightedTermScore` off $z^{f_0}$ (else 0). -/
def feat14WeightedOrder {n : ℕ} (S : TaggedHypersurface n) : ℝ :=
  let rem := (exponentSet S).erase (Finsupp.single (Fin.last n) (feat0MaxOrder S))
  if h : rem.Nonempty then rem.inf' h (weightedTermScore S) else 0
theorem feat14WeightedOrder_def {n : ℕ} (S : TaggedHypersurface n) : feat14WeightedOrder S =
    (let rem := (exponentSet S).erase (Finsupp.single (Fin.last n) (feat0MaxOrder S))
     if h : rem.Nonempty then rem.inf' h (weightedTermScore S) else 0) := (rfl)
/-- The boundary-aware weighted-order proxy $f_{14}$ is always nonnegative. -/
theorem feat14WeightedOrder_nonneg {n : ℕ} (S : TaggedHypersurface n) :
    0 ≤ feat14WeightedOrder S := by
  rw [feat14WeightedOrder_def]; dsimp only; split_ifs with h
  exacts [Finset.le_inf' h _ fun e _ ↦ weightedTermScore_nonneg S e, le_rfl]
/-- `feat14WeightedOrder S > 0` whenever `rem` is nonempty and all scores on `rem` are positive. -/
theorem feat14WeightedOrder_pos_of_forall_pos {n : ℕ} {S : TaggedHypersurface n}
    (hne : ((exponentSet S).erase (Finsupp.single (Fin.last n) (feat0MaxOrder S))).Nonempty)
    (hpos : ∀ e ∈ (exponentSet S).erase (Finsupp.single (Fin.last n) (feat0MaxOrder S)),
      0 < weightedTermScore S e) : 0 < feat14WeightedOrder S := by
  simpa only [feat14WeightedOrder_def, hne, ↓reduceDIte, Finset.lt_inf'_iff] using hpos
/-- `feat14WeightedOrder S = 0` when some non-$z^{f_0}$ monomial has zero residual base degree. -/
theorem feat14WeightedOrder_eq_zero_of_residualBaseDeg_eq_zero {n : ℕ} {S : TaggedHypersurface n}
    {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ (exponentSet S).erase (Finsupp.single (Fin.last n) (feat0MaxOrder S)))
    (hres : residualBaseDeg S e = 0) : feat14WeightedOrder S = 0 := by
  have hne : Finset.Nonempty _ := ⟨e, he⟩
  have hscore : weightedTermScore S e = 0 := by simp [weightedTermScore_def, hres]
  refine le_antisymm ?_ (feat14WeightedOrder_nonneg S)
  simp only [feat14WeightedOrder_def, hne, ↓reduceDIte]
  exact hscore ▸ Finset.inf'_le (weightedTermScore S) he
/-- Feature $f_{15}$ (`tau_directrix_proxy`): base variables absent from `minBaseExponentSet S`. -/
def feat15TauDirectrix {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ ∀ e ∈ minBaseExponentSet S, e j.castSucc = 0).card
theorem feat15TauDirectrix_def {n : ℕ} (S : TaggedHypersurface n) : feat15TauDirectrix S =
    (Finset.univ.filter fun j : Fin n ↦ ∀ e ∈ minBaseExponentSet S, e j.castSucc = 0).card := (rfl)
/-- Feature $f_{16}$ (`e_order_elim`): min positive $z$-exponent in `exponentSet S`, else `0`. -/
def feat16EOrderElim {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  let zPos := (exponentSet S).filter fun e ↦ 0 < e (Fin.last n)
  if h : zPos.Nonempty then zPos.inf' h (fun e ↦ e (Fin.last n)) else 0
theorem feat16EOrderElim_def {n : ℕ} (S : TaggedHypersurface n) : feat16EOrderElim S =
    (let zPos := (exponentSet S).filter fun e ↦ 0 < e (Fin.last n)
     if h : zPos.Nonempty then zPos.inf' h (fun e ↦ e (Fin.last n)) else 0) := (rfl)
/-- Feature $f_{17}$ (`embedding_dim_proxy`): variables occurring positively in `exponentSet S`. -/
def feat17EmbeddingDim {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) ↦ ∃ e ∈ exponentSet S, 0 < e v).card
theorem feat17EmbeddingDim_def {n : ℕ} (S : TaggedHypersurface n) : feat17EmbeddingDim S =
    (Finset.univ.filter fun v : Fin (n + 1) ↦ ∃ e ∈ exponentSet S, 0 < e v).card := (rfl)
/-- Feature $f_{18}$ (`wildness_index`): mixed/oblique terms ($|e| \ge p$) with $p \nmid e_v$. -/
def feat18WildnessIndex (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (S.monomials.filter fun pe ↦ isMixedOrObliqueTag pe.1 &&
    decide (p ≤ expDeg pe.2 ∧ ∃ v : Fin (n + 1), 0 < pe.2 v ∧ ¬ p ∣ pe.2 v)).length
theorem feat18WildnessIndex_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) :
    feat18WildnessIndex p S = (S.monomials.filter fun pe ↦ isMixedOrObliqueTag pe.1 &&
      decide (p ≤ expDeg pe.2 ∧ ∃ v : Fin (n + 1), 0 < pe.2 v ∧ ¬ p ∣ pe.2 v)).length := (rfl)
/-- Feature $f_{19}$ (`base_dim_max_locus_proxy`): base coords zero on `minBaseExponentSet S`. -/
def feat19BaseDimMaxLocus {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ ∀ e ∈ minBaseExponentSet S, e j.castSucc = 0).card
theorem feat19BaseDimMaxLocus_def {n : ℕ} (S : TaggedHypersurface n) : feat19BaseDimMaxLocus S =
    (Finset.univ.filter fun j : Fin n ↦ ∀ e ∈ minBaseExponentSet S, e j.castSucc = 0).card := (rfl)
theorem feat19BaseDimMaxLocus_eq_feat15TauDirectrix {n : ℕ} (S : TaggedHypersurface n) :
    feat19BaseDimMaxLocus S = feat15TauDirectrix S := (rfl)
/-- Feature $f_{20}$ (`base_comp_max_locus_proxy`): count $|\mathcal{M}_{\mathrm{base},\min}|$. -/
def feat20BaseCompMaxLocus {n : ℕ} (S : TaggedHypersurface n) : ℕ := (minBaseExponentSet S).card
theorem feat20BaseCompMaxLocus_def {n : ℕ} (S : TaggedHypersurface n) :
    feat20BaseCompMaxLocus S = (minBaseExponentSet S).card := (rfl)
/-- Base initial monomial ideal $I_{\mathrm{base}}$ generated by `minBaseExponentSet S`. -/
def baseInitialIdeal (R : Type*) [CommSemiring R] {n : ℕ} (S : TaggedHypersurface n) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span ((fun e ↦ MvPolynomial.monomial (projBase e) (1 : R)) ''
    (minBaseExponentSet S : Set (Fin (n + 1) →₀ ℕ)))
theorem baseInitialIdeal_def (R : Type*) [CommSemiring R] {n : ℕ} (S : TaggedHypersurface n) :
    baseInitialIdeal R S = Ideal.span ((fun e ↦ MvPolynomial.monomial (projBase e) (1 : R)) ''
      (minBaseExponentSet S : Set (Fin (n + 1) →₀ ℕ))) := (rfl)
/-- `baseInitialIdeal R S` is a genuine monomial ideal (`MvPolynomial.IsMonomialIdeal`). -/
theorem isMonomialIdeal_baseInitialIdeal (R : Type*) [CommSemiring R] {n : ℕ}
    (S : TaggedHypersurface n) : MvPolynomial.IsMonomialIdeal (baseInitialIdeal R S) := by
  rw [baseInitialIdeal_def, ← Set.image_image (g := fun m ↦ MvPolynomial.monomial m (1 : R))
    (f := projBase)]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _
/-- Over `[Nontrivial R]`, `monomial m 1 ∈ baseInitialIdeal R S` iff some `projBase e ≤ m`. -/
theorem monomial_mem_baseInitialIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    {S : TaggedHypersurface n} {m : Fin n →₀ ℕ} :
    MvPolynomial.monomial m (1 : R) ∈ baseInitialIdeal R S ↔
      ∃ e ∈ minBaseExponentSet S, projBase e ≤ m := by
  classical
  rw [baseInitialIdeal_def, ← Set.image_image (g := fun b ↦ MvPolynomial.monomial b (1 : R))
    (f := projBase), MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]; simp
/-- Finite set of all base exponent tuples `m : Fin n →₀ ℕ` of total degree `m.degree ≤ d`. -/
def boundedDegreeBaseExponents (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ d)).filter fun m ↦ m.degree ≤ d
theorem boundedDegreeBaseExponents_def (n d : ℕ) : boundedDegreeBaseExponents n d =
    (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ ↦ d)).filter fun m ↦ m.degree ≤ d := (rfl)
@[simp] theorem mem_boundedDegreeBaseExponents_iff {n d : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ boundedDegreeBaseExponents n d ↔ m.degree ≤ d := by
  rw [boundedDegreeBaseExponents_def, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro hdeg j; refine (?_ : m j ≤ m.degree).trans hdeg; rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
/-- Feature $f_{21}$ (`hilbert_samuel_base_value`): standard base monomials of degree $\le f_1$. -/
def feat21HilbertSamuelBase {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  (@Finset.filter _ (fun m ↦ MvPolynomial.monomial m (1 : ℚ) ∉ baseInitialIdeal ℚ S)
    (Classical.decPred _) (boundedDegreeBaseExponents n (feat1ElimOrder S))).card
theorem feat21HilbertSamuelBase_def {n : ℕ} (S : TaggedHypersurface n) :
    feat21HilbertSamuelBase S =
      (@Finset.filter _ (fun m ↦ MvPolynomial.monomial m (1 : ℚ) ∉ baseInitialIdeal ℚ S)
        (Classical.decPred _) (boundedDegreeBaseExponents n (feat1ElimOrder S))).card := (rfl)
/-- Ring-independence of `feat21HilbertSamuelBase` across nontrivial commutative semirings `R`. -/
theorem feat21HilbertSamuelBase_eq_card_ring (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ}
    (S : TaggedHypersurface n) : feat21HilbertSamuelBase S =
      (@Finset.filter _ (fun m ↦ MvPolynomial.monomial m (1 : R) ∉ baseInitialIdeal R S)
        (Classical.decPred _) (boundedDegreeBaseExponents n (feat1ElimOrder S))).card := by
  classical
  rw [feat21HilbertSamuelBase_def]; refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
  simp only [Finset.mem_filter, monomial_mem_baseInitialIdeal_iff]
/-- Stars-and-bars cardinality: `#(boundedDegreeBaseExponents n d) = (d + n).choose n`. -/
theorem card_boundedDegreeBaseExponents (n d : ℕ) :
    (boundedDegreeBaseExponents n d).card = (d + n).choose n := by
  induction n generalizing d with
  | zero =>
    rw [show boundedDegreeBaseExponents 0 d = {0} by ext m; simp [Subsingleton.elim m 0],
      Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih_n =>
    induction d with
    | zero =>
      rw [show boundedDegreeBaseExponents (n + 1) 0 = {0} by
        ext m; simp [Finsupp.degree_eq_zero_iff], Finset.card_singleton, zero_add, Nat.choose_self]
    | succ d ih_d =>
      have hpart := (Finset.card_filter_add_card_filter_not
        (s := boundedDegreeBaseExponents (n + 1) (d + 1)) (fun m ↦ m (Fin.last n) = 0)).symm
      have hzero : ((boundedDegreeBaseExponents (n + 1) (d + 1)).filter
          (fun m ↦ m (Fin.last n) = 0)).card = (boundedDegreeBaseExponents n (d + 1)).card := by
        refine Finset.card_bij (fun m _ ↦ projBase m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          fun m₀ hm₀ ↦ ?_
        · obtain ⟨hdeg, hz⟩ := Finset.mem_filter.mp hm
          rw [mem_boundedDegreeBaseExponents_iff] at hdeg ⊢
          rwa [degree_projBase_of_last_eq_zero hz, expDeg_def]
        · have hz₁ := (Finset.mem_filter.mp hm₁).2; have hz₂ := (Finset.mem_filter.mp hm₂).2
          ext v; refine Fin.lastCases (hz₁.trans hz₂.symm) (fun j ↦ ?_) v
          simpa using Finsupp.ext_iff.mp h j
        · let m : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.lastCases 0 (m₀ ·))
          have hproj : projBase m = m₀ := by ext j; simp [m]
          have hz : m (Fin.last n) = 0 := by simp [m]
          refine ⟨m, Finset.mem_filter.mpr ⟨?_, hz⟩, hproj⟩
          rw [mem_boundedDegreeBaseExponents_iff, ← expDeg_def,
            ← degree_projBase_of_last_eq_zero hz, hproj]
          exact mem_boundedDegreeBaseExponents_iff.mp hm₀
      have hpos : ((boundedDegreeBaseExponents (n + 1) (d + 1)).filter
          (fun m ↦ ¬ m (Fin.last n) = 0)).card = (boundedDegreeBaseExponents (n + 1) d).card := by
        let u : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1
        refine Finset.card_bij (fun m _ ↦ m - u) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          fun m₀ hm₀ ↦ ?_
        · obtain ⟨hdeg, hne⟩ := Finset.mem_filter.mp hm
          have hadd : m - u + u = m := Finsupp.sub_add_single_one_cancel hne
          have hdeg_eq : m.degree = (m - u).degree + 1 := by
            conv_lhs => rw [← hadd]
            rw [map_add, Finsupp.degree_single]
          rw [mem_boundedDegreeBaseExponents_iff] at hdeg ⊢; omega
        · rw [← Finsupp.sub_add_single_one_cancel (Finset.mem_filter.mp hm₁).2,
            ← Finsupp.sub_add_single_one_cancel (Finset.mem_filter.mp hm₂).2, h]
        · refine ⟨m₀ + u, Finset.mem_filter.mpr ⟨?_, by simp [u]⟩, add_tsub_cancel_right m₀ u⟩
          rw [mem_boundedDegreeBaseExponents_iff, map_add, Finsupp.degree_single]
          exact Nat.add_le_add_right (mem_boundedDegreeBaseExponents_iff.mp hm₀) 1
      have hchoose : (d + 1 + n).choose n + (d + (n + 1)).choose (n + 1) =
          (d + 1 + (n + 1)).choose (n + 1) := by
        rw [show d + 1 + n = d + n + 1 by omega, show d + (n + 1) = d + n + 1 by omega,
          show d + 1 + (n + 1) = (d + n + 1) + 1 by omega]
        exact (Nat.choose_succ_succ (d + n + 1) n).symm
      rw [hpart, hzero, hpos, ih_n (d + 1), ih_d, hchoose]
/-- Closed-form colength: `feat21HilbertSamuelBase S = (f_1 + n).choose n - #M_{base,min}`. -/
theorem feat21HilbertSamuelBase_eq_choose_sub_card {n : ℕ} (S : TaggedHypersurface n) :
    feat21HilbertSamuelBase S = (feat1ElimOrder S + n).choose n - (minBaseExponentSet S).card := by
  rw [feat21HilbertSamuelBase_def]
  set B := boundedDegreeBaseExponents n (feat1ElimOrder S)
  set M := (minBaseExponentSet S).image projBase
  have hMB : M ⊆ B := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨e, he, rfl⟩
    obtain ⟨hbase, hdeg⟩ := mem_minBaseExponentSet_iff.mp he
    rw [mem_boundedDegreeBaseExponents_iff,
      degree_projBase_of_last_eq_zero (mem_baseExponentSet_iff.mp hbase).2, hdeg]
  have hfilt : (@Finset.filter _ (fun m ↦ monomial m (1 : ℚ) ∉ baseInitialIdeal ℚ S)
      (Classical.decPred _) B) = B \ M := by
    classical
    ext m; simp only [Finset.mem_filter, Finset.mem_sdiff, monomial_mem_baseInitialIdeal_iff]
    refine and_congr_right fun hmB ↦ not_congr ⟨?_, ?_⟩
    · rintro ⟨e, he, hle⟩; obtain ⟨δ, rfl⟩ := exists_add_of_le hle
      obtain ⟨hbase, hedeg⟩ := mem_minBaseExponentSet_iff.mp he
      have hmdeg := mem_boundedDegreeBaseExponents_iff.mp hmB
      rw [map_add, degree_projBase_of_last_eq_zero (mem_baseExponentSet_iff.mp hbase).2,
        hedeg] at hmdeg
      have hδ : δ = 0 := by simpa [Finsupp.degree_eq_zero_iff] using (show δ.degree = 0 by omega)
      exact Finset.mem_image.mpr ⟨e, he, by simp [hδ]⟩
    · intro hmM; rcases Finset.mem_image.mp hmM with ⟨e, he, rfl⟩; exact ⟨e, he, le_rfl⟩
  have hMcard : M.card = (minBaseExponentSet S).card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hp ↦ projBase_eq_on_baseExponentSet
      (mem_minBaseExponentSet_iff.mp he₁).1 (mem_minBaseExponentSet_iff.mp he₂).1 hp
  rw [hfilt, Finset.card_sdiff_of_subset hMB, card_boundedDegreeBaseExponents, hMcard]
/-- Large sentinel `100` returned by `feat22JacMinOrd` when all monomial partials vanish. -/
def defaultJacSentinel : ℕ := 100
theorem defaultJacSentinel_def : defaultJacSentinel = 100 := (rfl)
/-- Feature $f_{22}$ (`jacobian_min_order`): min $|e| - 1$ when $p \nmid e_v$, else sentinel. -/
def feat22JacMinOrd (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  let jacPairs := ((exponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
    fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ p ∣ ev.1 ev.2)
  if h : jacPairs.Nonempty then jacPairs.inf' h (fun ev ↦ expDeg ev.1 - 1) else defaultJacSentinel
theorem feat22JacMinOrd_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : feat22JacMinOrd p S =
    (let jacPairs := ((exponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
      fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ p ∣ ev.1 ev.2)
     if h : jacPairs.Nonempty then jacPairs.inf' h (fun ev ↦ expDeg ev.1 - 1)
     else defaultJacSentinel) := (rfl)
/-- When $0 < e_v$, the derivative exponent $e - \mathbf{1}_v$ has total degree $|e| - 1$. -/
theorem expDeg_sub_single_one_of_pos {n : ℕ} {e : Fin (n + 1) →₀ ℕ} {v : Fin (n + 1)}
    (hv : 0 < e v) : expDeg (e - Finsupp.single v 1) = expDeg e - 1 := by
  have hadd := Finsupp.sub_add_single_one_cancel (Nat.pos_iff_ne_zero.mp hv)
  have hdeg := congrArg Finsupp.degree hadd
  rw [map_add, Finsupp.degree_single, ← expDeg_def, ← expDeg_def] at hdeg; omega
/-- Feature $f_{23}$ (`jacobian_nonzero_partials`): count of $(e, v)$ with $p \nmid e_v > 0$. -/
def feat23JacNonzero (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  ((exponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
    fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ p ∣ ev.1 ev.2).card
theorem feat23JacNonzero_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : feat23JacNonzero p S =
    ((exponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
      fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ p ∣ ev.1 ev.2).card := (rfl)
/-- Feature $f_{24}$ (`padic_depth_initial`): min $\nu_p(e_v)$ on initial terms ($e_v > 0$). -/
def feat24PadicDepth (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  let initPairs := ((initialExponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
    fun ev ↦ 0 < ev.1 ev.2)
  if h : initPairs.Nonempty then initPairs.inf' h (fun ev ↦ padicValNat p (ev.1 ev.2)) else 0
theorem feat24PadicDepth_def (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : feat24PadicDepth p S =
    (let initPairs := ((initialExponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
      fun ev ↦ 0 < ev.1 ev.2)
     if h : initPairs.Nonempty then initPairs.inf' h (fun ev ↦ padicValNat p (ev.1 ev.2))
     else 0) := (rfl)
/-- Feature $f_{25}$ (`boundary_mult_sum`): total boundary multiplicity $\sum_v \partial(v)$. -/
def feat25BoundaryMultSum {n : ℕ} (S : TaggedHypersurface n) : ℕ := ∑ v : Fin (n + 1), S.boundary v
theorem feat25BoundaryMultSum_def {n : ℕ} (S : TaggedHypersurface n) :
    feat25BoundaryMultSum S = ∑ v : Fin (n + 1), S.boundary v := (rfl)
/-- Full 26-component feature vector $\mathbf{f}(S) \in \mathbb{R}^{26}$ for parameter `p`. -/
def featureVec (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) : Fin 26 → ℝ := fun i ↦
  match i.val with
  | 0 => (feat0MaxOrder S : ℝ) | 1 => (feat1ElimOrder S : ℝ) | 2 => (feat2DimMaxLocus S : ℝ)
  | 3 => (feat3CompMaxLocus S : ℝ) | 4 => (feat4BoundaryCount S : ℝ)
  | 5 => (feat5ShadePenalty p S : ℝ) | 6 => (feat6JacVanish p S : ℝ) | 7 => feat7NewtonSlope S
  | 8 => (feat8EOrderBoundary S : ℝ) | 9 => (feat9MonomialPhase S : ℝ)
  | 10 => (feat10InsepInitial p S : ℝ) | 11 => feat11PlateauRisk S
  | 12 => (feat12FrobeniusDefect p S : ℝ) | 13 => (feat13CenterComplexity S : ℝ)
  | 14 => feat14WeightedOrder S | 15 => (feat15TauDirectrix S : ℝ)
  | 16 => (feat16EOrderElim S : ℝ) | 17 => (feat17EmbeddingDim S : ℝ)
  | 18 => (feat18WildnessIndex p S : ℝ) | 19 => (feat19BaseDimMaxLocus S : ℝ)
  | 20 => (feat20BaseCompMaxLocus S : ℝ) | 21 => (feat21HilbertSamuelBase S : ℝ)
  | 22 => (feat22JacMinOrd p S : ℝ) | 23 => (feat23JacNonzero p S : ℝ)
  | 24 => (feat24PadicDepth p S : ℝ) | _ => (feat25BoundaryMultSum S : ℝ)
section FeatureVecSimp
variable (p : ℕ) {n : ℕ} (S : TaggedHypersurface n)
@[simp] theorem featureVec_0 : featureVec p S 0 = (feat0MaxOrder S : ℝ) := (rfl)
@[simp] theorem featureVec_1 : featureVec p S 1 = (feat1ElimOrder S : ℝ) := (rfl)
@[simp] theorem featureVec_2 : featureVec p S 2 = (feat2DimMaxLocus S : ℝ) := (rfl)
@[simp] theorem featureVec_3 : featureVec p S 3 = (feat3CompMaxLocus S : ℝ) := (rfl)
@[simp] theorem featureVec_4 : featureVec p S 4 = (feat4BoundaryCount S : ℝ) := (rfl)
@[simp] theorem featureVec_5 : featureVec p S 5 = (feat5ShadePenalty p S : ℝ) := (rfl)
@[simp] theorem featureVec_6 : featureVec p S 6 = (feat6JacVanish p S : ℝ) := (rfl)
@[simp] theorem featureVec_7 : featureVec p S 7 = feat7NewtonSlope S := (rfl)
@[simp] theorem featureVec_8 : featureVec p S 8 = (feat8EOrderBoundary S : ℝ) := (rfl)
@[simp] theorem featureVec_9 : featureVec p S 9 = (feat9MonomialPhase S : ℝ) := (rfl)
@[simp] theorem featureVec_10 : featureVec p S 10 = (feat10InsepInitial p S : ℝ) := (rfl)
@[simp] theorem featureVec_11 : featureVec p S 11 = feat11PlateauRisk S := (rfl)
@[simp] theorem featureVec_12 : featureVec p S 12 = (feat12FrobeniusDefect p S : ℝ) := (rfl)
@[simp] theorem featureVec_13 : featureVec p S 13 = (feat13CenterComplexity S : ℝ) := (rfl)
@[simp] theorem featureVec_14 : featureVec p S 14 = feat14WeightedOrder S := (rfl)
@[simp] theorem featureVec_15 : featureVec p S 15 = (feat15TauDirectrix S : ℝ) := (rfl)
@[simp] theorem featureVec_16 : featureVec p S 16 = (feat16EOrderElim S : ℝ) := (rfl)
@[simp] theorem featureVec_17 : featureVec p S 17 = (feat17EmbeddingDim S : ℝ) := (rfl)
@[simp] theorem featureVec_18 : featureVec p S 18 = (feat18WildnessIndex p S : ℝ) := (rfl)
@[simp] theorem featureVec_19 : featureVec p S 19 = (feat19BaseDimMaxLocus S : ℝ) := (rfl)
@[simp] theorem featureVec_20 : featureVec p S 20 = (feat20BaseCompMaxLocus S : ℝ) := (rfl)
@[simp] theorem featureVec_21 : featureVec p S 21 = (feat21HilbertSamuelBase S : ℝ) := (rfl)
@[simp] theorem featureVec_22 : featureVec p S 22 = (feat22JacMinOrd p S : ℝ) := (rfl)
@[simp] theorem featureVec_23 : featureVec p S 23 = (feat23JacNonzero p S : ℝ) := (rfl)
@[simp] theorem featureVec_24 : featureVec p S 24 = (feat24PadicDepth p S : ℝ) := (rfl)
@[simp] theorem featureVec_25 : featureVec p S 25 = (feat25BoundaryMultSum S : ℝ) := (rfl)
end FeatureVecSimp
/-- Permuting `S.monomials` while keeping `S.boundary` fixed preserves `featureVec p S`. -/
theorem featureVec_congr_perm (p : ℕ) {n : ℕ} {S₁ S₂ : TaggedHypersurface n}
    (hperm : S₁.monomials.Perm S₂.monomials) (hbnd : S₁.boundary = S₂.boundary) :
    featureVec p S₁ = featureVec p S₂ := by
  have hexp : exponentSet S₁ = exponentSet S₂ := by
    ext e; simp only [mem_exponentSet_iff]; exact exists_congr fun _ ↦ hperm.mem_iff
  have hpz : pureZExponentSet S₁ = pureZExponentSet S₂ := by simp only [pureZExponentSet_def, hexp]
  have hbase : baseExponentSet S₁ = baseExponentSet S₂ := by simp only [baseExponentSet_def, hexp]
  have hexc : excExponent S₁ = excExponent S₂ := by
    rw [excExponent_def, excExponent_def, ordZ_def, ordZ_def, ordProxy_def, ordProxy_def, hexp, hpz]
  have hf0 : feat0MaxOrder S₁ = feat0MaxOrder S₂ := hexc
  have hf1 : feat1ElimOrder S₁ = feat1ElimOrder S₂ := by simp only [feat1ElimOrder_def, hbase]
  have hinit : initialExponentSet S₁ = initialExponentSet S₂ := by
    simp only [initialExponentSet_def, hexp, hexc]
  have hmbase : minBaseExponentSet S₁ = minBaseExponentSet S₂ := by
    simp only [minBaseExponentSet_def, hbase, hf1]
  have hf5 : feat5ShadePenalty p S₁ = feat5ShadePenalty p S₂ := (hperm.filter _).length_eq
  have hf9 : feat9MonomialPhase S₁ = feat9MonomialPhase S₂ := by
    rw [feat9MonomialPhase_def, feat9MonomialPhase_def, isMonomialPhaseBool_def,
      isMonomialPhaseBool_def, hperm.all_eq, hperm.all_eq]
  have hf18 : feat18WildnessIndex p S₁ = feat18WildnessIndex p S₂ := (hperm.filter _).length_eq
  have hwts : weightedTermScore S₁ = weightedTermScore S₂ := by
    ext e; simp [weightedTermScore_def, residualBaseDeg_def, hbnd, hf0]
  have hf14 : feat14WeightedOrder S₁ = feat14WeightedOrder S₂ := by
    simp only [feat14WeightedOrder_def, hexp, hf0, hwts]
  have hf21 : feat21HilbertSamuelBase S₁ = feat21HilbertSamuelBase S₂ := by
    simp only [feat21HilbertSamuelBase_eq_choose_sub_card, hf1, hmbase]
  funext i; dsimp only [featureVec]
  simp only [feat2DimMaxLocus_def, feat3CompMaxLocus_def, feat4BoundaryCount_def,
    feat6JacVanish_def, feat7NewtonSlope_def, feat8EOrderBoundary_def, feat10InsepInitial_def,
    feat11PlateauRisk_def, feat12FrobeniusDefect_def, feat13CenterComplexity_def,
    feat15TauDirectrix_def, feat16EOrderElim_def, feat17EmbeddingDim_def,
    feat19BaseDimMaxLocus_def, feat20BaseCompMaxLocus_def, feat22JacMinOrd_def,
    feat23JacNonzero_def, feat24PadicDepth_def, feat25BoundaryMultSum_def, hexp, hpz, hbase, hf0,
    hf1, hinit, hmbase, hbnd, hf5, hf9, hf14, hf18, hf21]

/-! ### 3. Characteristic-`p` Jacobian and `p`-Adic Valuation Bridges -/

/-- Over `[Field K] [CharP K p]`, $\partial_v X^e \ne 0$ iff $e_v > 0$ and $p \nmid e_v$. -/
theorem pderiv_monomial_one_ne_zero_iff {p : ℕ} {K : Type*} [Field K] [CharP K p] {n : ℕ}
    (v : Fin (n + 1)) (e : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.pderiv v (MvPolynomial.monomial e (1 : K)) ≠ 0 ↔ 0 < e v ∧ ¬ p ∣ e v := by
  rw [pderiv_monomial, one_mul, Ne, monomial_eq_zero, CharP.cast_eq_zero_iff K p (e v)]
  rcases Nat.eq_zero_or_pos (e v) with h0 | hpos <;> simp [*]
/-- `feat6JacVanish p S = 1` iff every $X^e$ ($e \in \mathcal{M}$) has zero formal gradient. -/
theorem feat6JacVanish_eq_one_iff_pderiv_zero {p : ℕ} (K : Type*) [Field K] [CharP K p]
    {n : ℕ} (S : TaggedHypersurface n) :
    feat6JacVanish p S = 1 ↔ ∀ e ∈ exponentSet S, ∀ v : Fin (n + 1),
      MvPolynomial.pderiv v (MvPolynomial.monomial e (1 : K)) = 0 := by
  rw [feat6JacVanish_def]; split_ifs with h
  · simp only [true_iff]; intro e he v; by_contra hne
    obtain ⟨hpos, hnd⟩ := (pderiv_monomial_one_ne_zero_iff (K := K) v e).mp hne
    exact hnd (h e he v hpos)
  · simp only [false_iff]; intro hall; apply h; intro e he v hpos; by_contra hnd
    exact (pderiv_monomial_one_ne_zero_iff (K := K) v e).mpr ⟨hpos, hnd⟩ (hall e he v)
/-- `feat23JacNonzero p S` counts pairs $(e, v)$ in $\mathcal{M}$ with $\partial_v X^e \ne 0$. -/
theorem feat23JacNonzero_eq_card_pderiv_ne_zero {p : ℕ} (K : Type*) [Field K] [CharP K p]
    {n : ℕ} (S : TaggedHypersurface n) : feat23JacNonzero p S =
      (@Finset.filter _
        (fun ev : (Fin (n + 1) →₀ ℕ) × Fin (n + 1) ↦
          MvPolynomial.pderiv ev.2 (MvPolynomial.monomial ev.1 (1 : K)) ≠ 0)
        (Classical.decPred _) (exponentSet S ×ˢ Finset.univ)).card := by
  classical
  rw [feat23JacNonzero_def]; refine congrArg Finset.card (Finset.ext fun ⟨e, v⟩ ↦ ?_)
  simp only [Finset.mem_filter, (pderiv_monomial_one_ne_zero_iff (K := K) v e).symm]
/-- For prime `p` and nonempty positive initial coords, $f_{10} = 1 \iff 1 \le f_{24}$. -/
theorem feat10InsepInitial_eq_one_iff_padicDepth {p : ℕ} [Fact p.Prime] {n : ℕ}
    {S : TaggedHypersurface n}
    (hne : (((initialExponentSet S ×ˢ (Finset.univ : Finset (Fin (n + 1)))).filter
      fun ev ↦ 0 < ev.1 ev.2)).Nonempty) :
    feat10InsepInitial p S = 1 ↔ 1 ≤ feat24PadicDepth p S := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  simp only [feat10InsepInitial_def, feat24PadicDepth_def, hne, ↓reduceDIte, Finset.le_inf'_iff,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
  have hdvd : ∀ a : ℕ, 0 < a → (p ∣ a ↔ 1 ≤ padicValNat p a) := fun a ha ↦ by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp1 (Nat.pos_iff_ne_zero.mp ha),
      pow_one]
  split_ifs with hall
  · simp only [true_iff]; exact fun e v ⟨he, hv⟩ ↦ (hdvd (e v) hv).mp (hall e he v hv)
  · simp only [false_iff, not_forall]; push Not at hall; obtain ⟨e, he, v, hv, hnd⟩ := hall
    exact ⟨e, v, ⟨he, hv⟩, fun hle ↦ hnd ((hdvd (e v) hv).mpr hle)⟩

/-! ### 4. Section 5 Evaluation Harness, Discretization `Π`, and Counterexample Inputs -/

/-- Monomial-phase leading-rank normalization (`\eqref{eq:monomial-normalization}`). -/
def IsMonomialNormalized {k : ℕ} [NeZero k] (R : (Fin 26 → ℝ) → Lex (Fin k → ℝ)) : Prop :=
  ∀ f : Fin 26 → ℝ, (f 9 = 1 → ofLex (R f) 0 = 0) ∧ (f 9 = 0 → 0 < ofLex (R f) 0)
theorem isMonomialNormalized_def {k : ℕ} [NeZero k] (R : (Fin 26 → ℝ) → Lex (Fin k → ℝ)) :
    IsMonomialNormalized R =
      ∀ f : Fin 26 → ℝ, (f 9 = 1 → ofLex (R f) 0 = 0) ∧ (f 9 = 0 → 0 < ofLex (R f) 0) := (rfl)
@[simp] theorem isMonomialNormalized_iff {k : ℕ} [NeZero k]
    {R : (Fin 26 → ℝ) → Lex (Fin k → ℝ)} : IsMonomialNormalized R ↔
      ∀ f : Fin 26 → ℝ, (f 9 = 1 → ofLex (R f) 0 = 0) ∧ (f 9 = 0 → 0 < ofLex (R f) 0) := Iff.rfl
/-- Constructive decidability of `IsMonomialPhase` via `isMonomialPhaseBool`. -/
instance instDecidableIsMonomialPhase {n : ℕ} (S : TaggedHypersurface n) :
    Decidable (IsMonomialPhase S) :=
  decidable_of_iff (isMonomialPhaseBool S = true) (by rw [isMonomialPhase_def])
/-- First step $\tau \le K$ entering monomial phase, or `K + 1` if unreached within `K` steps. -/
def stoppingIndex {n : ℕ} (S : TaggedHypersurface n) (K : ℕ) : ℕ :=
  if h : ∃ t ≤ K, IsMonomialPhase (simulatorTrajectory S t) then Nat.find h else K + 1
theorem stoppingIndex_def {n : ℕ} (S : TaggedHypersurface n) (K : ℕ) : stoppingIndex S K =
    if h : ∃ t ≤ K, IsMonomialPhase (simulatorTrajectory S t) then Nat.find h else K + 1 := (rfl)
/-- If monomial phase is never reached for $t \le K$, `stoppingIndex S K = K + 1`. -/
theorem stoppingIndex_eq_succ_of_forall_not {n : ℕ} {S : TaggedHypersurface n} {K : ℕ}
    (h : ∀ t ≤ K, ¬ IsMonomialPhase (simulatorTrajectory S t)) : stoppingIndex S K = K + 1 := by
  have hno : ¬ ∃ t ≤ K, IsMonomialPhase (simulatorTrajectory S t) := fun ⟨t, ht, hm⟩ ↦ h t ht hm
  simp only [stoppingIndex_def, hno, ↓reduceDIte]
/-- When `stoppingIndex S K ≤ K`, the state at `stoppingIndex S K` is in monomial phase. -/
theorem isMonomialPhase_stoppingIndex {n : ℕ} {S : TaggedHypersurface n} {K : ℕ}
    (h : stoppingIndex S K ≤ K) : IsMonomialPhase (simulatorTrajectory S (stoppingIndex S K)) := by
  rw [stoppingIndex_def] at h ⊢; split_ifs at h with hex
  · simpa only [hex, ↓reduceDIte] using (Nat.find_spec hex).2
  · omega
/-- Every step $t < \mathrm{stoppingIndex}(S, K)$ with $t \le K$ is not in monomial phase. -/
theorem not_isMonomialPhase_of_lt_stoppingIndex {n : ℕ} {S : TaggedHypersurface n} {K t : ℕ}
    (hlt : t < stoppingIndex S K) (htK : t ≤ K) : ¬ IsMonomialPhase (simulatorTrajectory S t) := by
  rw [stoppingIndex_def] at hlt; split_ifs at hlt with hex
  exacts [fun hm ↦ (Nat.find_min hex hlt) ⟨htK, hm⟩, fun hm ↦ hex ⟨t, htK, hm⟩]
/-- If no step $j \le m'$ ($m' \le K$) is monomial, $m' < \mathrm{stoppingIndex}(S, K)$. -/
theorem lt_stoppingIndex_of_forall_le_not_isMonomialPhase {n : ℕ} {S : TaggedHypersurface n}
    {K m' : ℕ} (hmK : m' ≤ K) (hnot : ∀ j ≤ m', ¬ IsMonomialPhase (simulatorTrajectory S j)) :
    m' < stoppingIndex S K := by
  by_contra! hle; exact hnot _ hle (isMonomialPhase_stoppingIndex (hle.trans hmK))
/-- Finite-horizon harness bounded-delay condition up to cap `K` and `stoppingIndex S K`. -/
def IsHarnessBoundedDelay {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K m : ℕ) : Prop :=
  let traj := fun t ↦ featureVec p (simulatorTrajectory S t)
  ∀ t : ℕ, t + m ≤ K → t + m < stoppingIndex S K → runningBest R traj (t + m) < runningBest R traj t
theorem isHarnessBoundedDelay_def {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K m : ℕ) : IsHarnessBoundedDelay p R S K m =
      (let traj := fun t ↦ featureVec p (simulatorTrajectory S t)
       ∀ t : ℕ, t + m ≤ K → t + m < stoppingIndex S K →
         runningBest R traj (t + m) < runningBest R traj t) := (rfl)
@[simp] theorem isHarnessBoundedDelay_iff {Γ : Type*} [LinearOrder Γ] {p : ℕ} {n : ℕ}
    {R : (Fin 26 → ℝ) → Γ} {S : TaggedHypersurface n} {K m : ℕ} :
    IsHarnessBoundedDelay p R S K m ↔ ∀ t : ℕ, t + m ≤ K → t + m < stoppingIndex S K →
      runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) (t + m) <
        runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) t := Iff.rfl
/-- Refutation criterion for `IsHarnessBoundedDelay` on a pre-monomial window $[t, t + m]$. -/
theorem not_isHarnessBoundedDelay_of_window {Γ : Type*} [LinearOrder Γ] {p : ℕ} {n : ℕ}
    {R : (Fin 26 → ℝ) → Γ} {S : TaggedHypersurface n} {K m t : ℕ}
    (htm : t + m ≤ K) (hnonMono : ∀ j ≤ t + m, ¬ IsMonomialPhase (simulatorTrajectory S j))
    (hle : runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) t ≤
      runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) (t + m)) :
    ¬ IsHarnessBoundedDelay p R S K m := fun hBD ↦
  not_lt_of_ge hle (hBD t htm (lt_stoppingIndex_of_forall_le_not_isMonomialPhase htm hnonMono))
/-- Window equivalence when $\tau \le K$, $r_0(\mathbf{f}_\tau) = 0$, $r_0(\mathbf{f}_j) > 0$. -/
theorem isHarnessBoundedDelay_iff_window {k : ℕ} [NeZero k] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Lex (Fin k → ℝ)) (S : TaggedHypersurface n) (K m : ℕ)
    (hτK : stoppingIndex S K ≤ K)
    (hτ0 : ofLex (R (featureVec p (simulatorTrajectory S (stoppingIndex S K)))) 0 = 0)
    (hpos : ∀ j < stoppingIndex S K, 0 < ofLex (R (featureVec p (simulatorTrajectory S j))) 0) :
    IsHarnessBoundedDelay p R S K m ↔
      ∀ t < stoppingIndex S K, ∃ s ∈ Finset.Icc (t + 1) (min (t + m) (stoppingIndex S K)),
        runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) s <
          runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) (s - 1) := by
  set traj := fun j ↦ featureVec p (simulatorTrajectory S j); set τ := stoppingIndex S K
  constructor
  · intro hBD t htτ; rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (hBD t (by omega) (by omega)) (lt_irrefl _)
    · by_cases htm : t + m < τ
      · obtain ⟨s, hs, hstep⟩ :=
          (runningBest_add_lt_iff_exists_strict_step R traj t m).mp (hBD t (by omega) htm)
        rw [min_eq_left (le_of_lt htm)]; exact ⟨s, hs, hstep⟩
      · refine ⟨τ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        obtain ⟨j, hj, heq⟩ := exists_le_eq_runningBest R traj (τ - 1)
        have hjpos : 0 < ofLex (runningBest R traj (τ - 1)) 0 := heq ▸ hpos j (by omega)
        have hlex : R (traj τ) < runningBest R traj (τ - 1) := by
          refine ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), ?_⟩
          change ofLex (R (featureVec p (simulatorTrajectory S τ))) 0 <
            ofLex (runningBest R traj (τ - 1)) 0; rwa [hτ0]
        exact (runningBest_le_apply le_rfl).trans_lt hlex
  · intro hwin t _ htm; obtain ⟨s, hs, hstep⟩ := hwin t (by omega)
    rw [min_eq_left (le_of_lt htm)] at hs
    exact (runningBest_add_lt_iff_exists_strict_step R traj t m).mpr ⟨s, hs, hstep⟩
/-- Specialization of `isHarnessBoundedDelay_iff_window` under `IsMonomialNormalized R`. -/
theorem isHarnessBoundedDelay_iff_window_of_isMonomialNormalized {k : ℕ} [NeZero k] (p : ℕ)
    {n : ℕ} {R : (Fin 26 → ℝ) → Lex (Fin k → ℝ)} (hNorm : IsMonomialNormalized R)
    (S : TaggedHypersurface n) (K m : ℕ) (hτK : stoppingIndex S K ≤ K) :
    IsHarnessBoundedDelay p R S K m ↔
      ∀ t < stoppingIndex S K, ∃ s ∈ Finset.Icc (t + 1) (min (t + m) (stoppingIndex S K)),
        runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) s <
          runningBest R (fun j ↦ featureVec p (simulatorTrajectory S j)) (s - 1) := by
  refine isHarnessBoundedDelay_iff_window p R S K m hτK ?_ fun j hj ↦ ?_
  · refine (hNorm _).1 ?_; rw [featureVec_9, Nat.cast_eq_one, feat9MonomialPhase_eq_one_iff]
    exact isMonomialPhase_stoppingIndex hτK
  · refine (hNorm _).2 ?_; rw [featureVec_9, Nat.cast_eq_zero, feat9MonomialPhase_eq_zero_iff]
    exact not_isMonomialPhase_of_lt_stoppingIndex hj (le_of_lt (hj.trans_le hτK))
/-- Harness primary-order alignment constraint on drops of `feat0MaxOrder`. -/
def IsOrderAligned {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
    feat0MaxOrder (simulatorTrajectory S t) < feat0MaxOrder (simulatorTrajectory S (t - 1)) →
    R (featureVec p (simulatorTrajectory S t)) < R (featureVec p (simulatorTrajectory S (t - 1)))
theorem isOrderAligned_def {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K : ℕ) : IsOrderAligned p R S K =
      ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
        feat0MaxOrder (simulatorTrajectory S t) < feat0MaxOrder (simulatorTrajectory S (t - 1)) →
        R (featureVec p (simulatorTrajectory S t)) <
          R (featureVec p (simulatorTrajectory S (t - 1))) := (rfl)
@[simp] theorem isOrderAligned_iff {Γ : Type*} [LinearOrder Γ] {p : ℕ} {n : ℕ}
    {R : (Fin 26 → ℝ) → Γ} {S : TaggedHypersurface n} {K : ℕ} : IsOrderAligned p R S K ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
        feat0MaxOrder (simulatorTrajectory S t) < feat0MaxOrder (simulatorTrajectory S (t - 1)) →
        R (featureVec p (simulatorTrajectory S t)) <
          R (featureVec p (simulatorTrajectory S (t - 1))) := Iff.rfl
/-- Harness secondary weighted-order alignment constraint on drops of `feat14WeightedOrder`. -/
def IsWeightedOrderAligned {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
    feat14WeightedOrder (simulatorTrajectory S t) <
      feat14WeightedOrder (simulatorTrajectory S (t - 1)) →
    R (featureVec p (simulatorTrajectory S t)) < R (featureVec p (simulatorTrajectory S (t - 1)))
theorem isWeightedOrderAligned_def {Γ : Type*} [LinearOrder Γ] (p : ℕ) {n : ℕ}
    (R : (Fin 26 → ℝ) → Γ) (S : TaggedHypersurface n) (K : ℕ) : IsWeightedOrderAligned p R S K =
      ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
        feat14WeightedOrder (simulatorTrajectory S t) <
          feat14WeightedOrder (simulatorTrajectory S (t - 1)) →
        R (featureVec p (simulatorTrajectory S t)) <
          R (featureVec p (simulatorTrajectory S (t - 1))) := (rfl)
@[simp] theorem isWeightedOrderAligned_iff {Γ : Type*} [LinearOrder Γ] {p : ℕ} {n : ℕ}
    {R : (Fin 26 → ℝ) → Γ} {S : TaggedHypersurface n} {K : ℕ} : IsWeightedOrderAligned p R S K ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ K → t < stoppingIndex S K →
        feat14WeightedOrder (simulatorTrajectory S t) <
          feat14WeightedOrder (simulatorTrajectory S (t - 1)) →
        R (featureVec p (simulatorTrajectory S t)) <
          R (featureVec p (simulatorTrajectory S (t - 1))) := Iff.rfl
/-- Raw integer discretization map `discretizeInt` from Section 7.2 (`\Pi_{\mathbb{Z}}`). -/
def discretizeInt (c : Fin 5 → ℝ) : Lex (Fin 5 → ℤ) :=
  toLex ![⌊c 0⌋, ⌊100 * c 1⌋, ⌊10 * (c 2 + 50)⌋,
    5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋, ⌊10 * (c 4 + 20)⌋]
theorem discretizeInt_def (c : Fin 5 → ℝ) : discretizeInt c =
    toLex ![⌊c 0⌋, ⌊100 * c 1⌋, ⌊10 * (c 2 + 50)⌋,
      5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋, ⌊10 * (c 4 + 20)⌋] := (rfl)
/-- Well-founded natural-number discretization map `discretize` from Section 7.2 (`\Pi`). -/
def discretize (c : Fin 5 → ℝ) : Lex (Fin 5 → ℕ) :=
  toLex ![(⌊c 0⌋).toNat, (⌊100 * c 1⌋).toNat, (⌊10 * (c 2 + 50)⌋).toNat,
    (5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋).toNat, (⌊10 * (c 4 + 20)⌋).toNat]
theorem discretize_def (c : Fin 5 → ℝ) : discretize c =
    toLex ![(⌊c 0⌋).toNat, (⌊100 * c 1⌋).toNat, (⌊10 * (c 2 + 50)⌋).toNat,
      (5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋).toNat, (⌊10 * (c 4 + 20)⌋).toNat] := (rfl)
section DiscretizeSimp
variable (c : Fin 5 → ℝ)
@[simp] theorem ofLex_discretizeInt_0 : discretizeInt c 0 = ⌊c 0⌋ := (rfl)
@[simp] theorem ofLex_discretizeInt_1 : discretizeInt c 1 = ⌊100 * c 1⌋ := (rfl)
@[simp] theorem ofLex_discretizeInt_2 : discretizeInt c 2 = ⌊10 * (c 2 + 50)⌋ := (rfl)
@[simp] theorem ofLex_discretizeInt_3 :
    discretizeInt c 3 = 5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋ := (rfl)
@[simp] theorem ofLex_discretizeInt_4 : discretizeInt c 4 = ⌊10 * (c 4 + 20)⌋ := (rfl)
@[simp] theorem ofLex_discretize_0 : discretize c 0 = (⌊c 0⌋).toNat := (rfl)
@[simp] theorem ofLex_discretize_1 : discretize c 1 = (⌊100 * c 1⌋).toNat := (rfl)
@[simp] theorem ofLex_discretize_2 : discretize c 2 = (⌊10 * (c 2 + 50)⌋).toNat := (rfl)
@[simp] theorem ofLex_discretize_3 :
    discretize c 3 = (5000 - ⌊100 * Real.log (1 + max 0 (-c 3))⌋).toNat := (rfl)
@[simp] theorem ofLex_discretize_4 : discretize c 4 = (⌊10 * (c 4 + 20)⌋).toNat := (rfl)
end DiscretizeSimp
/-- Nonnegativity agreement between `discretize c` and `discretizeInt c` without truncation. -/
theorem natCast_ofLex_discretize_eq_discretizeInt {c : Fin 5 → ℝ}
    (hc0 : 0 ≤ c 0) (hc1 : 0 ≤ c 1) (hc2 : -50 ≤ c 2)
    (hc3 : ⌊100 * Real.log (1 + max 0 (-c 3))⌋ ≤ 5000) (hc4 : -20 ≤ c 4) (i : Fin 5) :
    (ofLex (discretize c) i : ℤ) = ofLex (discretizeInt c) i := by
  fin_cases i
  · exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr hc0)
  · exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
  · exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
  · exact Int.toNat_of_nonneg (by omega)
  · exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
/-- Counterexample polynomial from Lemma 1. -/
def cleanLexCounterexamplePoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 4) R :=
  X 3 ^ 3 + X 0 ^ 7 + X 3 ^ 5 * X 1 ^ 2 + X 3 ^ 3 * X 0 ^ 2 * X 2 ^ 4 * X 1 ^ 6 +
    X 3 ^ 3 * X 0 ^ 2 * X 2 ^ 6 * X 1 ^ 3 + X 3 ^ 4 * X 2 ^ 6 * X 1 ^ 5
theorem cleanLexCounterexamplePoly_def (R : Type*) [CommSemiring R] : cleanLexCounterexamplePoly R =
    X 3 ^ 3 + X 0 ^ 7 + X 3 ^ 5 * X 1 ^ 2 + X 3 ^ 3 * X 0 ^ 2 * X 2 ^ 4 * X 1 ^ 6 +
      X 3 ^ 3 * X 0 ^ 2 * X 2 ^ 6 * X 1 ^ 3 + X 3 ^ 4 * X 2 ^ 6 * X 1 ^ 5 := (rfl)
/-- Simulator presentation of Lemma 1's counterexample hypersurface in ambient dimension $4$. -/
def cleanLexCounterexampleInput : TaggedHypersurface 3 :=
  ⟨[(tagPureZ, mkExp4 0 0 0 3), (tagPureBase, mkExp4 7 0 0 0), (tagMixed, mkExp4 0 2 0 5),
    (tagMixed, mkExp4 2 6 4 3), (tagMixed, mkExp4 2 3 6 3), (tagMixed, mkExp4 0 5 6 4)], 0⟩
theorem cleanLexCounterexampleInput_def : cleanLexCounterexampleInput =
    ⟨[(tagPureZ, mkExp4 0 0 0 3), (tagPureBase, mkExp4 7 0 0 0), (tagMixed, mkExp4 0 2 0 5),
      (tagMixed, mkExp4 2 6 4 3), (tagMixed, mkExp4 2 3 6 3), (tagMixed, mkExp4 0 5 6 4)], 0⟩ :=
  (rfl)
/-- Counterexample polynomial $z^3 + x^{12} + y^6 + w^9 y^4 + x^9 y^8 w^{10}$ from Lemma 2. -/
def discCounterexamplePoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 4) R :=
  X 3 ^ 3 + X 0 ^ 12 + X 1 ^ 6 + X 2 ^ 9 * X 1 ^ 4 + X 0 ^ 9 * X 1 ^ 8 * X 2 ^ 10
theorem discCounterexamplePoly_def (R : Type*) [CommSemiring R] : discCounterexamplePoly R =
    X 3 ^ 3 + X 0 ^ 12 + X 1 ^ 6 + X 2 ^ 9 * X 1 ^ 4 + X 0 ^ 9 * X 1 ^ 8 * X 2 ^ 10 := (rfl)
/-- Simulator presentation of Lemma 2's counterexample hypersurface in ambient dimension $4$. -/
def discCounterexampleInput : TaggedHypersurface 3 :=
  ⟨[(tagPureZ, mkExp4 0 0 0 3), (tagPureBase, mkExp4 12 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
    (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 9 8 10 0)], 0⟩
theorem discCounterexampleInput_def : discCounterexampleInput =
    ⟨[(tagPureZ, mkExp4 0 0 0 3), (tagPureBase, mkExp4 12 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
      (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 9 8 10 0)], 0⟩ := (rfl)
private lemma monomial_mkExp4_one {R : Type*} [CommSemiring R] (ex ey ew ez : ℕ) :
    MvPolynomial.monomial (mkExp4 ex ey ew ez) (1 : R) =
      X 0 ^ ex * X 1 ^ ey * X 2 ^ ew * X 3 ^ ez := by
  have heq : mkExp4 ex ey ew ez =
      Finsupp.single 0 ex + Finsupp.single 1 ey + Finsupp.single 2 ew + Finsupp.single 3 ez := by
    ext v; fin_cases v <;> simp
  rw [heq]; simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
private lemma support_sum_map_monomial_one_of_nodup {σ R : Type*} [CommSemiring R] [Nontrivial R]
    [DecidableEq σ] {l : List (σ →₀ ℕ)} (hl : l.Nodup) :
    (l.map fun e ↦ MvPolynomial.monomial e (1 : R)).sum.support = l.toFinset := by
  have hcoeff (p q : MvPolynomial σ R) (m) : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hl; ext m
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.mem_insert,
      MvPolynomial.mem_support_iff, hcoeff, MvPolynomial.coeff_monomial]
    by_cases hma : a = m
    · subst hma; have h0 : (as.map fun e ↦ monomial e (1 : R)).sum.coeff a = 0 := by
        rw [← MvPolynomial.notMem_support_iff, ih hnodup, List.mem_toFinset]; exact hnot
      simp [h0, one_ne_zero]
    · simp only [hma, ↓reduceIte, zero_add, Ne.symm hma, false_or]
      rw [← MvPolynomial.mem_support_iff, ih hnodup]
/-- Any two `IsPolynomialPresentation` encodings of `f` have `Perm`-equivalent monomial lists. -/
theorem perm_monomials_of_isPolynomialPresentation {R : Type*} [CommSemiring R] {n : ℕ}
    {S₁ S₂ : TaggedHypersurface n} {f : MvPolynomial (Fin (n + 1)) R}
    (h₁ : IsPolynomialPresentation S₁ f) (h₂ : IsPolynomialPresentation S₂ f) :
    S₁.monomials.Perm S₂.monomials ∧ S₁.boundary = S₂.boundary := by
  obtain ⟨hn₁, hs₁, hb₁, ht₁⟩ := (isPolynomialPresentation_iff S₁ f).mp h₁
  obtain ⟨hn₂, hs₂, hb₂, ht₂⟩ := (isPolynomialPresentation_iff S₂ f).mp h₂
  have hexp : (S₁.monomials.map Prod.snd).Perm (S₂.monomials.map Prod.snd) :=
    (List.perm_ext_iff_of_nodup hn₁ hn₂).mpr fun e ↦ by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hs₁, hs₂]
  have hmap : ∀ {ms : List (String × (Fin (n + 1) →₀ ℕ))}, (∀ p ∈ ms, p.1 = canonicalTag p.2) →
      (ms.map Prod.snd).map (fun e ↦ (canonicalTag e, e)) = ms := by
    intro ms htag; induction ms with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, ih fun q hq ↦ htag q (List.mem_cons_of_mem _ hq)]
      exact congrArg (· :: ps) (Prod.ext (htag p List.mem_cons_self).symm rfl)
  exact ⟨hmap ht₁ ▸ hmap ht₂ ▸ hexp.map (fun e ↦ (canonicalTag e, e)), hb₁.trans hb₂.symm⟩
/-- `cleanLexCounterexampleInput` presents `cleanLexCounterexamplePoly R` over `[Nontrivial R]`. -/
theorem isPolynomialPresentation_cleanLexCounterexampleInput (R : Type*) [CommSemiring R]
    [Nontrivial R] :
    IsPolynomialPresentation cleanLexCounterexampleInput (cleanLexCounterexamplePoly R) := by
  rw [isPolynomialPresentation_iff]
  have hnodup : (cleanLexCounterexampleInput.monomials.map Prod.snd).Nodup := by
    simp [cleanLexCounterexampleInput_def]
  have hpoly : cleanLexCounterexamplePoly R =
      ((cleanLexCounterexampleInput.monomials.map Prod.snd).map
        fun e ↦ MvPolynomial.monomial e (1 : R)).sum := by
    rw [cleanLexCounterexampleInput_def, cleanLexCounterexamplePoly_def]; dsimp only
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    repeat rw [monomial_mkExp4_one]
    ring
  refine ⟨hnodup, hpoly ▸ (support_sum_map_monomial_one_of_nodup hnodup).symm, rfl, ?_⟩
  rw [cleanLexCounterexampleInput_def]; dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    canonicalTag_def, isPureZExponent_mkExp4, isPureBaseExponent_mkExp4, tagPureZ_def,
    tagPureBase_def, tagMixed_def]; decide
/-- `discCounterexampleInput` presents `discCounterexamplePoly R` over `[Nontrivial R]`. -/
theorem isPolynomialPresentation_discCounterexampleInput (R : Type*) [CommSemiring R]
    [Nontrivial R] :
    IsPolynomialPresentation discCounterexampleInput (discCounterexamplePoly R) := by
  rw [isPolynomialPresentation_iff]
  have hnodup : (discCounterexampleInput.monomials.map Prod.snd).Nodup := by
    simp [discCounterexampleInput_def]
  have hpoly : discCounterexamplePoly R = ((discCounterexampleInput.monomials.map Prod.snd).map
      fun e ↦ MvPolynomial.monomial e (1 : R)).sum := by
    rw [discCounterexampleInput_def, discCounterexamplePoly_def]; dsimp only
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    repeat rw [monomial_mkExp4_one]
    ring
  refine ⟨hnodup, hpoly ▸ (support_sum_map_monomial_one_of_nodup hnodup).symm, rfl, ?_⟩
  rw [discCounterexampleInput_def]; dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    canonicalTag_def, isPureZExponent_mkExp4, isPureBaseExponent_mkExp4, tagPureZ_def,
    tagPureBase_def, tagMixed_def]; decide

end Papers.arxiv_2602_06553
