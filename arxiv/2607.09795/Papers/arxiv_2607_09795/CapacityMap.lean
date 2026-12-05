module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhyun Jeong, Sangmok Shin, Seungnyun
   Kim, Jiao Wu, Byonghyo Shim, "Large Multimodal Model-Based Environment-Aware Mobility
   Management", arXiv:2607.09795 (v1), https://arxiv.org/abs/2607.09795. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09795.ChannelModel
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Filter.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Channel Capacity Map and Large-Antenna Analysis

Formalizes static ideal and NLoS capacities, dynamic achievable capacity, the channel capacity map
(CCM) with nonnegative Fresnel reflectance, normalized second-moment expectations (including
unconditional instantiation on $\mathcal{CN}(0, \mathbf{I}_L)$), Jensen's upper bound on expected
MISO-OFDM capacity, and 1D ULA / 2D UPA asymptotic steering-vector orthogonality and
spatial-average norm convergence under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2607_09795
open MeasureTheory TauCeti.Probability
open scoped ComplexConjugate ComplexOrder

/-- Ideal large-antenna static channel capacity $R_{\mathrm{ideal}}(m)$. -/
noncomputable def idealCapacity (B Pt σnSq : ℝ) (S L : ℕ) (β : Fin L → Fin S → ℝ) : ℝ :=
  B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l s)
theorem idealCapacity_def (B Pt σnSq : ℝ) (S L : ℕ) (β : Fin L → Fin S → ℝ) :
    idealCapacity B Pt σnSq S L β =
      B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l s) := by rfl
/-- Decomposition of ideal capacity into the direct path ($l = 0$) and $L$ reflected paths. -/
theorem idealCapacity_succ (B Pt σnSq : ℝ) (S L : ℕ) (β : Fin (L + 1) → Fin S → ℝ) :
    idealCapacity B Pt σnSq S (L + 1) β =
      B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq * (β 0 s + ∑ l : Fin L, β l.succ s)) := by
  simp only [idealCapacity_def, Fin.sum_univ_succ]
/-- Static non-line-of-sight channel capacity $R_{\mathrm{nlos}}(m)$ over `Fin.succ l`. -/
noncomputable def nlosCapacity (B Pt σnSq : ℝ) (S L : ℕ) (β : Fin (L + 1) → Fin S → ℝ) : ℝ :=
  B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l.succ s)
theorem nlosCapacity_def (B Pt σnSq : ℝ) (S L : ℕ) (β : Fin (L + 1) → Fin S → ℝ) :
    nlosCapacity B Pt σnSq S L β =
      B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l.succ s) := by rfl
/-- Real-valued binary LoS indicator $c_{\mathrm{los}} \in \{0, 1\}$. -/
def losIndicatorVal (cLos : Bool) : ℝ := if cLos then 1 else 0
theorem losIndicatorVal_def (cLos : Bool) : losIndicatorVal cLos = if cLos then 1 else 0 := by rfl
@[simp] theorem losIndicatorVal_true : losIndicatorVal true = 1 := by rfl
@[simp] theorem losIndicatorVal_false : losIndicatorVal false = 0 := by rfl
theorem losIndicatorVal_nonneg (cLos : Bool) : 0 ≤ losIndicatorVal cLos := by cases cLos <;> simp
theorem losIndicatorVal_le_one (cLos : Bool) : losIndicatorVal cLos ≤ 1 := by cases cLos <;> simp
/-- Dynamic achievable channel capacity $R(m)$. -/
def achievableCapacity (cLos : Bool) (rIdeal rNlos : ℝ) : ℝ :=
  losIndicatorVal cLos * rIdeal + (1 - losIndicatorVal cLos) * rNlos
theorem achievableCapacity_def (cLos : Bool) (rIdeal rNlos : ℝ) : achievableCapacity cLos rIdeal
    rNlos = losIndicatorVal cLos * rIdeal + (1 - losIndicatorVal cLos) * rNlos := by rfl
@[simp] theorem achievableCapacity_true (rIdeal rNlos : ℝ) :
    achievableCapacity true rIdeal rNlos = rIdeal := by simp [achievableCapacity_def]
@[simp] theorem achievableCapacity_false (rIdeal rNlos : ℝ) :
    achievableCapacity false rIdeal rNlos = rNlos := by simp [achievableCapacity_def]

/-- Per-path, per-subcarrier large-scale fading coefficients $\beta_{m,l}[s]$ using nonnegative
Fresnel reflectance $\lvert\Gamma_{\mathrm{TE}}(\psi)\rvert$ on planar specular reflectors. -/
noncomputable def geometricLSFC (c fc B : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) :
    Fin (L + 1) → Fin S → ℝ :=
  Fin.cases (fun s ↦ pathGain c (subcarrierFreq fc B S s) (kAbs s) 1 0 0 (‖pUE - pSBS‖ / c))
    fun l s ↦ let ψ := incidenceAngle (reflectors l) pUE pSBS
      pathGain c (subcarrierFreq fc B S s) (kAbs s)
        (fresnelReflectance (reflectors l).permittivity ψ) (reflectors l).roughness ψ
        (reflectionDelay c (reflectors l) pUE pSBS)
theorem geometricLSFC_def (c fc B : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) :
    geometricLSFC c fc B S L kAbs pUE pSBS reflectors =
      Fin.cases (fun s ↦ pathGain c (subcarrierFreq fc B S s) (kAbs s) 1 0 0 (‖pUE - pSBS‖ / c))
        fun l s ↦ let ψ := incidenceAngle (reflectors l) pUE pSBS
          pathGain c (subcarrierFreq fc B S s) (kAbs s)
            (fresnelReflectance (reflectors l).permittivity ψ) (reflectors l).roughness ψ
            (reflectionDelay c (reflectors l) pUE pSBS) := by rfl
@[simp] theorem geometricLSFC_zero (c fc B : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) (s : Fin S) :
    geometricLSFC c fc B S L kAbs pUE pSBS reflectors 0 s =
      pathGain c (subcarrierFreq fc B S s) (kAbs s) 1 0 0 (‖pUE - pSBS‖ / c) := by rfl
@[simp] theorem geometricLSFC_succ (c fc B : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) (l : Fin L)
    (s : Fin S) : geometricLSFC c fc B S L kAbs pUE pSBS reflectors l.succ s =
      pathGain c (subcarrierFreq fc B S s) (kAbs s)
        (fresnelReflectance (reflectors l).permittivity (incidenceAngle (reflectors l) pUE pSBS))
        (reflectors l).roughness (incidenceAngle (reflectors l) pUE pSBS)
        (reflectionDelay c (reflectors l) pUE pSBS) := by rfl
/-- Channel capacity map $f_{\mathrm{ccm}} = (R_{\mathrm{ideal}}(m), R_{\mathrm{nlos}}(m))$. -/
noncomputable def ccmMap (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) : ℝ × ℝ :=
  let β := geometricLSFC c fc B S L kAbs pUE pSBS reflectors
  (idealCapacity B Pt σnSq S (L + 1) β, nlosCapacity B Pt σnSq S L β)
theorem ccmMap_def (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) :
    ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors =
      (idealCapacity B Pt σnSq S (L + 1) (geometricLSFC c fc B S L kAbs pUE pSBS reflectors),
       nlosCapacity B Pt σnSq S L (geometricLSFC c fc B S L kAbs pUE pSBS reflectors)) := by rfl
@[simp] theorem ccmMap_fst (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) :
    (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).1 = idealCapacity B Pt σnSq S (L + 1)
      (geometricLSFC c fc B S L kAbs pUE pSBS reflectors) := by rfl
@[simp] theorem ccmMap_snd (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pUE pSBS : EuclideanSpace ℝ (Fin 3)) (reflectors : Fin L → PlanarReflector) :
    (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2 = nlosCapacity B Pt σnSq S L
      (geometricLSFC c fc B S L kAbs pUE pSBS reflectors) := by rfl
/-- Flattens a UPA vector in $\mathbb{C}^{N_x \times N_y}$ into $\mathbb{C}^{N_x N_y}$. -/
noncomputable def flattenUPA (Nx Ny : ℕ) (v : EuclideanSpace ℂ (Fin Nx × Fin Ny)) :
    EuclideanSpace ℂ (Fin (Nx * Ny)) :=
  (WithLp.equiv 2 (Fin (Nx * Ny) → ℂ)).symm fun k ↦ v (finProdFinEquiv.symm k)
theorem flattenUPA_def (Nx Ny : ℕ) (v : EuclideanSpace ℂ (Fin Nx × Fin Ny)) : flattenUPA Nx Ny v =
    (WithLp.equiv 2 (Fin (Nx * Ny) → ℂ)).symm fun k ↦ v (finProdFinEquiv.symm k) := by rfl
@[simp] theorem flattenUPA_apply (Nx Ny : ℕ) (v : EuclideanSpace ℂ (Fin Nx × Fin Ny))
    (k : Fin (Nx * Ny)) : flattenUPA Nx Ny v k = v (finProdFinEquiv.symm k) := by rfl
@[simp] theorem norm_flattenUPA (Nx Ny : ℕ) (v : EuclideanSpace ℂ (Fin Nx × Fin Ny)) :
    ‖flattenUPA Nx Ny v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp finProdFinEquiv.symm fun ij ↦ ‖v ij‖ ^ 2

/-- Direct and planar-reflected path gains in `geometricLSFC` are nonnegative on the physical
non-coincident domain. -/
theorem geometricLSFC_nonneg {c fc B : ℝ} {S L : ℕ} (hc : 0 < c) {s : Fin S}
    (hfs : 0 < subcarrierFreq fc B S s) (kAbs : Fin S → ℝ) {pUE pSBS : EuclideanSpace ℝ (Fin 3)}
    (hUE : pUE ≠ pSBS) {reflectors : Fin L → PlanarReflector}
    (href : ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS) (j : Fin (L + 1)) :
    0 ≤ geometricLSFC c fc B S L kAbs pUE pSBS reflectors j s := by
  refine Fin.cases ?_ ?_ j
  · rw [geometricLSFC_zero]
    exact pathGain_nonneg zero_le_one hfs (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hUE)) hc)
  · intro l; rw [geometricLSFC_succ]
    exact pathGain_nonneg (fresnelReflectance_nonneg _ _) hfs (reflectionDelay_pos hc (href l))
/-- Ideal static capacity is nonnegative under $B, P_{\mathrm{t}} \ge 0$, $\sigma_{\mathrm{n}}^2 >
0$, and nonnegative path gains. -/
theorem idealCapacity_nonneg {B Pt σnSq : ℝ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq)
    {S L : ℕ} {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s) :
    0 ≤ idealCapacity B Pt σnSq S L β := by
  rw [idealCapacity_def]
  refine mul_nonneg hB (Finset.sum_nonneg fun s _ ↦ Real.logb_nonneg (by norm_num) ?_)
  have hs : 0 ≤ ∑ l : Fin L, β l s := Finset.sum_nonneg fun l _ ↦ hβ l s
  linarith [mul_nonneg (div_nonneg hPt hσ.le) hs]
/-- NLoS static capacity is nonnegative under $B, P_{\mathrm{t}} \ge 0$, $\sigma_{\mathrm{n}}^2 >
0$, and nonnegative NLoS path gains. -/
theorem nlosCapacity_nonneg {B Pt σnSq : ℝ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq)
    {S L : ℕ} {β : Fin (L + 1) → Fin S → ℝ} (hβ : ∀ l : Fin L, ∀ s : Fin S, 0 ≤ β l.succ s) :
    0 ≤ nlosCapacity B Pt σnSq S L β := by
  rw [nlosCapacity_def]
  refine mul_nonneg hB (Finset.sum_nonneg fun s _ ↦ Real.logb_nonneg (by norm_num) ?_)
  have hs : 0 ≤ ∑ l : Fin L, β l.succ s := Finset.sum_nonneg fun l _ ↦ hβ l s
  linarith [mul_nonneg (div_nonneg hPt hσ.le) hs]
/-- Nonnegative LoS and total NLoS gains under $\sigma_{\mathrm{n}}^2 > 0$ ensure
$R_{\mathrm{nlos}}(m) \le R_{\mathrm{ideal}}(m)$. -/
theorem nlosCapacity_le_idealCapacity {B Pt σnSq : ℝ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq)
    {S L : ℕ} {β : Fin (L + 1) → Fin S → ℝ} (hβ0 : ∀ s : Fin S, 0 ≤ β 0 s)
    (hβsum : ∀ s : Fin S, 0 ≤ ∑ l : Fin L, β l.succ s) :
    nlosCapacity B Pt σnSq S L β ≤ idealCapacity B Pt σnSq S (L + 1) β := by
  rw [nlosCapacity_def, idealCapacity_succ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hB
  have hc : 0 ≤ Pt / σnSq := div_nonneg hPt hσ.le
  have hp1 : 0 ≤ Pt / σnSq * ∑ l : Fin L, β l.succ s := mul_nonneg hc (hβsum s)
  have hle := mul_le_mul_of_nonneg_left (show ∑ l : Fin L, β l.succ s ≤
    β 0 s + ∑ l : Fin L, β l.succ s by linarith [hβ0 s]) hc
  exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
/-- Dynamic achievable capacity dominates static NLoS capacity under $\sigma_{\mathrm{n}}^2 > 0$. -/
theorem nlosCapacity_le_achievableCapacity (cLos : Bool) {B Pt σnSq : ℝ} (hB : 0 ≤ B)
    (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {S L : ℕ} {β : Fin (L + 1) → Fin S → ℝ}
    (hβ0 : ∀ s : Fin S, 0 ≤ β 0 s) (hβsum : ∀ s : Fin S, 0 ≤ ∑ l : Fin L, β l.succ s) :
    nlosCapacity B Pt σnSq S L β ≤ achievableCapacity cLos
      (idealCapacity B Pt σnSq S (L + 1) β) (nlosCapacity B Pt σnSq S L β) := by
  have h := nlosCapacity_le_idealCapacity hB hPt hσ hβ0 hβsum; cases cLos <;> simp [h]
/-- Dynamic achievable capacity is bounded above by ideal capacity under
$\sigma_{\mathrm{n}}^2 > 0$. -/
theorem achievableCapacity_le_idealCapacity (cLos : Bool) {B Pt σnSq : ℝ} (hB : 0 ≤ B)
    (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {S L : ℕ} {β : Fin (L + 1) → Fin S → ℝ}
    (hβ0 : ∀ s : Fin S, 0 ≤ β 0 s) (hβsum : ∀ s : Fin S, 0 ≤ ∑ l : Fin L, β l.succ s) :
    achievableCapacity cLos (idealCapacity B Pt σnSq S (L + 1) β)
      (nlosCapacity B Pt σnSq S L β) ≤ idealCapacity B Pt σnSq S (L + 1) β := by
  have h := nlosCapacity_le_idealCapacity hB hPt hσ hβ0 hβsum; cases cLos <;> simp [h]
/-- The NLoS component `(ccmMap ...).2` is nonnegative when mirror image points avoid the SBS. -/
theorem ccmMap_snd_nonneg {c fc B Pt σnSq : ℝ} {S L : ℕ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt)
    (hσ : 0 < σnSq) (hc : 0 < c) (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s)
    (kAbs : Fin S → ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) {reflectors : Fin L → PlanarReflector}
    (href : ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS) :
    0 ≤ (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2 := by
  rw [ccmMap_snd]; refine nlosCapacity_nonneg hB hPt hσ fun l s ↦ ?_; rw [geometricLSFC_succ]
  exact pathGain_nonneg (fresnelReflectance_nonneg _ _) (hfs s) (reflectionDelay_pos hc (href l))
/-- On the non-coincident domain, `(ccmMap ...).2` never exceeds `achievableCapacity`. -/
theorem ccmMap_snd_le_achievableCapacity (cLos : Bool) {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) (hc : 0 < c)
    (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s) (kAbs : Fin S → ℝ)
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hUE : pUE ≠ pSBS) {reflectors : Fin L → PlanarReflector}
    (href : ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS) :
    (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2 ≤ achievableCapacity cLos
      (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).1
      (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2 := by
  rw [ccmMap_fst, ccmMap_snd]; exact nlosCapacity_le_achievableCapacity cLos hB hPt hσ
    (fun s ↦ geometricLSFC_nonneg hc (hfs s) kAbs hUE href 0)
    (fun s ↦ Finset.sum_nonneg fun l _ ↦ geometricLSFC_nonneg hc (hfs s) kAbs hUE href l.succ)
/-- On the non-coincident domain, `achievableCapacity` never exceeds `(ccmMap ...).1`. -/
theorem achievableCapacity_ccmMap_le_fst (cLos : Bool) {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) (hc : 0 < c)
    (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s) (kAbs : Fin S → ℝ)
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hUE : pUE ≠ pSBS) {reflectors : Fin L → PlanarReflector}
    (href : ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS) :
    achievableCapacity cLos (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).1
      (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2 ≤
      (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).1 := by
  rw [ccmMap_fst, ccmMap_snd]; exact achievableCapacity_le_idealCapacity cLos hB hPt hσ
    (fun s ↦ geometricLSFC_nonneg hc (hfs s) kAbs hUE href 0)
    (fun s ↦ Finset.sum_nonneg fun l _ ↦ geometricLSFC_nonneg hc (hfs s) kAbs hUE href l.succ)

private theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset μ s hs), ih hs]
private theorem tendsto_sum_finset {α ι : Type*} (l : Filter α) (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private noncomputable def channelPairCoeff (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (β : Fin L → Fin S → ℝ) (τ θ φ : Fin L → ℝ) (s : Fin S) (l p : Fin L) : ℂ :=
  (Real.sqrt (β p s) : ℂ) * (Real.sqrt (β l s) : ℂ) *
    subcarrierPhaseVec fc B (τ p) S s * star (subcarrierPhaseVec fc B (τ l) S s) *
    inner ℂ (upaSteeringVec d lam (θ l) (φ l) Nx Ny) (upaSteeringVec d lam (θ p) (φ p) Nx Ny)
private theorem channelPairCoeff_diag (fc B d lam : ℝ) (Nx Ny S L : ℕ) {β : Fin L → Fin S → ℝ}
    {s : Fin S} {p : Fin L} (hβ : 0 ≤ β p s) (τ θ φ : Fin L → ℝ) :
    channelPairCoeff fc B d lam Nx Ny S L β τ θ φ s p p =
      ((((Nx * Ny : ℕ) : ℝ) * β p s : ℝ) : ℂ) := by
  have hb : subcarrierPhaseVec fc B (τ p) S s * star (subcarrierPhaseVec fc B (τ p) S s) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      subcarrierPhaseVec_apply, Complex.norm_exp_I_mul_ofReal]; norm_num
  have ha : inner ℂ (upaSteeringVec d lam (θ p) (φ p) Nx Ny)
      (upaSteeringVec d lam (θ p) (φ p) Nx Ny) = ((Nx * Ny : ℕ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast; rw [upaSteeringVec_norm_sq]; norm_cast
  have hsqrt : (Real.sqrt (β p s) : ℂ) * (Real.sqrt (β p s) : ℂ) = (β p s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hβ
  simp only [channelPairCoeff]; push_cast at ha ⊢
  linear_combination (norm := ring) ((subcarrierPhaseVec fc B (τ p) S s *
    star (subcarrierPhaseVec fc B (τ p) S s)) * inner ℂ (upaSteeringVec d lam (θ p) (φ p) Nx Ny)
      (upaSteeringVec d lam (θ p) (φ p) Nx Ny)) * hsqrt + (β p s : ℂ) * inner ℂ
        (upaSteeringVec d lam (θ p) (φ p) Nx Ny) (upaSteeringVec d lam (θ p) (φ p) Nx Ny) * hb +
    (β p s : ℂ) * ha
private theorem channelVec_norm_sq_eq_sum (fc B d lam : ℝ) (Nx Ny S L : ℕ)
    (β : Fin L → Fin S → ℝ) (τ θ φ : Fin L → ℝ) (α : Fin L → ℂ) (s : Fin S) :
    ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s‖ ^ 2 = ∑ l : Fin L,
      ∑ p : Fin L, Complex.reCLM
        (channelPairCoeff fc B d lam Nx Ny S L β τ θ φ s l p * (α p * star (α l))) := by
  set v := channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s
  rw [show ‖v‖ ^ 2 = Complex.re (inner ℂ v v) by simp [sq],
    show v = _ from channelVec_def fc B d lam Nx Ny S L _ s, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.reCLM_apply, channelPairCoeff]; congr 1
  have hconj_β : star (Real.sqrt (β l s) : ℂ) = (Real.sqrt (β l s) : ℂ) := Complex.conj_ofReal _
  simp only [starRingEnd_apply, star_mul, hconj_β]; ring
/-- Integrability of the squared channel-vector norm under subcarrier-dependent path gains. -/
theorem integrable_channelVec_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fc B d lam : ℝ) (Nx Ny S L : ℕ) (β : Fin L → Fin S → ℝ) (τ θ φ : Fin L → ℝ)
    (α : Fin L → Ω → ℂ) (hInt : ∀ p l : Fin L, Integrable (fun ω ↦ α p ω * star (α l ω)) μ)
    (s : Fin S) : Integrable (fun ω ↦
      ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s‖ ^ 2) μ := by
  rw [show (fun ω ↦ ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s‖ ^ 2) =
      fun ω ↦ ∑ l : Fin L, ∑ p : Fin L, Complex.reCLM (channelPairCoeff fc B d lam Nx Ny S L β τ θ φ
        s l p * (α p ω * star (α l ω))) by
    ext ω; exact channelVec_norm_sq_eq_sum fc B d lam Nx Ny S L β τ θ φ (fun l ↦ α l ω) s]
  exact integrable_sum_finset μ _ fun l _ ↦ integrable_sum_finset μ _ fun p _ ↦
    Complex.reCLM.integrable_comp ((hInt p l).const_mul _)
/-- Exact expectation $\mathbb{E}[\Vert \mathbf{h}_m[s] \Vert_2^2] = N_x N_y \sum_{l=0}^{L-1}
\beta_{m,l}[s]$ for uncorrelated unit-variance small-scale fading. -/
theorem expected_channelVec_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fc B d lam : ℝ) (Nx Ny S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s)
    (τ θ φ : Fin L → ℝ) (α : Fin L → Ω → ℂ)
    (hInt : ∀ p l : Fin L, Integrable (fun ω ↦ α p ω * star (α l ω)) μ)
    (hVar : ∀ l : Fin L, ∫ ω, ‖α l ω‖ ^ 2 ∂μ = 1)
    (hUncorr : ∀ p l : Fin L, p ≠ l → ∫ ω, α p ω * star (α l ω) ∂μ = 0) (s : Fin S) :
    ∫ ω, ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s‖ ^ 2 ∂μ =
      ((Nx * Ny : ℕ) : ℝ) * ∑ l : Fin L, β l s := by
  classical
  let K := channelPairCoeff fc B d lam Nx Ny S L β τ θ φ s
  rw [show (fun ω ↦ ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s‖ ^ 2) =
      fun ω ↦ ∑ l : Fin L, ∑ p : Fin L, Complex.reCLM (K l p * (α p ω * star (α l ω))) by
    ext ω; exact channelVec_norm_sq_eq_sum fc B d lam Nx Ny S L β τ θ φ (fun l ↦ α l ω) s,
    integral_sum_finset μ _ fun l _ ↦ integrable_sum_finset μ _ fun p _ ↦
      Complex.reCLM.integrable_comp ((hInt p l).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_sum_finset μ _ fun p _ ↦ Complex.reCLM.integrable_comp ((hInt p l).const_mul _)]
  have hterm : ∀ p : Fin L, (∫ ω, Complex.reCLM (K l p * (α p ω * star (α l ω))) ∂μ) =
      if p = l then ((Nx * Ny : ℕ) : ℝ) * β l s else 0 := by
    intro p; split_ifs with hpl
    · subst hpl
      have hK : K p p = ((((Nx * Ny : ℕ) : ℝ) * β p s : ℝ) : ℂ) :=
        channelPairCoeff_diag fc B d lam Nx Ny S L (hβ p s) τ θ φ
      rw [show (fun ω ↦ Complex.reCLM (K p p * (α p ω * star (α p ω)))) =
          fun ω ↦ (((Nx * Ny : ℕ) : ℝ) * β p s) * ‖α p ω‖ ^ 2 by
        ext ω; rw [hK, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re],
        integral_const_mul, hVar p, mul_one]
    · rw [Complex.reCLM.integral_comp_comm ((hInt p l).const_mul _), integral_const_mul,
        hUncorr p l hpl, mul_zero, map_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Normalized second-moment identity: dividing the expected squared channel norm by $N_x N_y \ge 1$
yields $\sum_{l=0}^{L-1} \beta_{m,l}[s]$. -/
theorem expected_norm_sq_div_n_eq_sum_beta {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fc B d lam : ℝ) {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (S L : ℕ)
    {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s) (τ θ φ : Fin L → ℝ) (α : Fin L → Ω → ℂ)
    (hInt : ∀ p l : Fin L, Integrable (fun ω ↦ α p ω * star (α l ω)) μ)
    (hVar : ∀ l : Fin L, ∫ ω, ‖α l ω‖ ^ 2 ∂μ = 1)
    (hUncorr : ∀ p l : Fin L, p ≠ l → ∫ ω, α p ω * star (α l ω) ∂μ = 0) (s : Fin S) :
    (∫ ω, ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s‖ ^ 2 ∂μ) /
        ((Nx * Ny : ℕ) : ℝ) = ∑ l : Fin L, β l s := by
  rw [expected_channelVec_norm_sq μ fc B d lam Nx Ny S L hβ τ θ φ α hInt hVar hUncorr s]
  have hpos : (0 : ℝ) < ((Nx * Ny : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega))
  exact mul_div_cancel_left₀ _ hpos.ne'
private theorem integrable_subcarrier_logb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : ℝ} (hc : 0 ≤ c) {N : ℕ} {v : Ω → EuclideanSpace ℂ (Fin N)}
    (hInt : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + c * ‖v ω‖ ^ 2)) μ := by
  have hcont : Continuous (fun x : ℝ ↦ Real.logb 2 (1 + c * max x 0)) := Continuous.logb
    (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))) fun x ↦ by
      linarith [mul_nonneg hc (le_max_right x 0)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.logb 2 (1 + c * ‖v ω‖ ^ 2)) μ := by
    rw [show (fun ω ↦ Real.logb 2 (1 + c * ‖v ω‖ ^ 2)) =
        (fun x : ℝ ↦ Real.logb 2 (1 + c * max x 0)) ∘ (fun ω ↦ ‖v ω‖ ^ 2) by ext ω; simp]
    exact hcont.comp_aestronglyMeasurable hInt.aestronglyMeasurable
  refine (hInt.const_mul (c / Real.log 2)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hx : 0 ≤ c * ‖v ω‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith)), Real.logb]
  refine (div_le_div_of_nonneg_right (b := c * ‖v ω‖ ^ 2) ?_ hlog2.le).trans_eq (by ring)
  linarith [Real.log_le_sub_one_of_pos (x := 1 + c * ‖v ω‖ ^ 2) (by linarith)]
/-- Integrability of `channelCapacity` under $P_{\mathrm{t}} \ge 0$, $\sigma_{\mathrm{n}}^2 > 0$,
and $N \ge 1$. -/
theorem integrable_channelCapacity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B Pt σnSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {N : ℕ} (hN : 1 ≤ N) (S : ℕ)
    (h : Fin S → Ω → EuclideanSpace ℂ (Fin N))
    (hInt : ∀ s : Fin S, Integrable (fun ω ↦ ‖h s ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ channelCapacity B Pt σnSq N S (fun s ↦ h s ω)) μ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hc : 0 ≤ Pt / ((N : ℝ) * σnSq) := div_nonneg hPt (mul_pos hNpos hσ).le
  simp only [channelCapacity_def]
  exact (integrable_sum_finset μ _ fun s _ ↦ integrable_subcarrier_logb μ hc (hInt s)).const_mul B
/-- Jensen's upper bound on expected MISO-OFDM channel capacity. -/
theorem expected_channelCapacity_le_idealCapacity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B Pt σnSq : ℝ} (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {Nx Ny : ℕ} (hN : 1 ≤ Nx * Ny)
    (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s)
    (h : Fin S → Ω → EuclideanSpace ℂ (Fin (Nx * Ny)))
    (hInt : ∀ s : Fin S, Integrable (fun ω ↦ ‖h s ω‖ ^ 2) μ)
    (hExp : ∀ s : Fin S, ∫ ω, ‖h s ω‖ ^ 2 ∂μ = ((Nx * Ny : ℕ) : ℝ) * ∑ l : Fin L, β l s) :
    ∫ ω, channelCapacity B Pt σnSq (Nx * Ny) S (fun s ↦ h s ω) ∂μ ≤
      idealCapacity B Pt σnSq S L β := by
  have hN_pos : (0 : ℝ) < ((Nx * Ny : ℕ) : ℝ) := by exact_mod_cast (show 0 < Nx * Ny by omega)
  set c : ℝ := Pt / (((Nx * Ny : ℕ) : ℝ) * σnSq)
  have hc_nonneg : 0 ≤ c := div_nonneg hPt (mul_pos hN_pos hσ).le
  simp only [channelCapacity_def, idealCapacity_def]
  rw [integral_const_mul,
    integral_sum_finset μ _ fun s _ ↦ integrable_subcarrier_logb μ hc_nonneg (hInt s)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hB
  set m : ℝ := 1 + Pt / σnSq * ∑ l : Fin L, β l s
  have hm_pos : 0 < m := by
    linarith [mul_nonneg (div_nonneg hPt hσ.le) (Finset.sum_nonneg (s := .univ) fun l _ ↦ hβ l s)]
  set a : ℝ := 1 / (m * Real.log 2)
  let rhs : Ω → ℝ := fun ω ↦ (Real.logb 2 m + a * (1 - m)) + (a * c) * ‖h s ω‖ ^ 2
  have hpwise : ∀ ω : Ω, Real.logb 2 (1 + c * ‖h s ω‖ ^ 2) ≤ rhs ω := fun ω ↦ by
    have hnum_pos : 0 < 1 + c * ‖h s ω‖ ^ 2 := by positivity
    have htan := Real.log_le_sub_one_of_pos (div_pos hnum_pos hm_pos)
    rw [Real.log_div hnum_pos.ne' hm_pos.ne'] at htan
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (div_le_div_of_nonneg_right (show Real.log (1 + c * ‖h s ω‖ ^ 2) ≤
      Real.log m + ((1 + c * ‖h s ω‖ ^ 2) / m - 1) by linarith) hlog2.le).trans_eq ?_
    simp only [rhs, a, Real.logb]
    have hm_ne : m ≠ 0 := hm_pos.ne'; have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'; field_simp; ring
  refine (integral_mono (integrable_subcarrier_logb μ hc_nonneg (hInt s))
    ((integrable_const _).add ((hInt s).const_mul (a * c))) hpwise).trans_eq ?_
  change ∫ ω, (Real.logb 2 m + a * (1 - m)) + (a * c) * ‖h s ω‖ ^ 2 ∂μ = Real.logb 2 m
  rw [integral_add (integrable_const _) ((hInt s).const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul, hExp s]
  have hcN : c * ((Nx * Ny : ℕ) : ℝ) = Pt / σnSq := by
    simp only [c]; have hN_ne : ((Nx * Ny : ℕ) : ℝ) ≠ 0 := hN_pos.ne'; field_simp
  calc Real.logb 2 m + a * (1 - m) + a * c * (((Nx * Ny : ℕ) : ℝ) * ∑ l : Fin L, β l s)
      = Real.logb 2 m + a * ((1 - m) + (c * ((Nx * Ny : ℕ) : ℝ)) * ∑ l : Fin L, β l s) := by ring
    _ = Real.logb 2 m + a * ((1 - (1 + Pt / σnSq * ∑ l : Fin L, β l s)) +
          (Pt / σnSq) * ∑ l : Fin L, β l s) := by rw [hcN]
    _ = Real.logb 2 m := by ring
/-- End-to-end Jensen upper bound on `channelVec` for uncorrelated unit-variance fading. -/
theorem expected_channelCapacity_channelVec_le_idealCapacity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (fc : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (d lam : ℝ) {Pt σnSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s)
    (τ θ φ : Fin L → ℝ) (α : Fin L → Ω → ℂ)
    (hInt : ∀ p l : Fin L, Integrable (fun ω ↦ α p ω * star (α l ω)) μ)
    (hVar : ∀ l : Fin L, ∫ ω, ‖α l ω‖ ^ 2 ∂μ = 1)
    (hUncorr : ∀ p l : Fin L, p ≠ l → ∫ ω, α p ω * star (α l ω) ∂μ = 0) :
    ∫ ω, channelCapacity B Pt σnSq (Nx * Ny) S (fun s ↦ flattenUPA Nx Ny
      (channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s)) ∂μ ≤
      idealCapacity B Pt σnSq S L β :=
  expected_channelCapacity_le_idealCapacity μ hB hPt hσ (Nat.mul_le_mul hNx hNy) S L hβ
    (fun s ω ↦ flattenUPA Nx Ny
      (channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, α l ω, τ l, θ l, φ l⟩) s))
    (fun s ↦ by simpa only [norm_flattenUPA] using
      integrable_channelVec_norm_sq μ fc B d lam Nx Ny S L β τ θ φ α hInt s)
    (fun s ↦ by simpa only [norm_flattenUPA] using
      expected_channelVec_norm_sq μ fc B d lam Nx Ny S L hβ τ θ φ α hInt hVar hUncorr s)
private theorem cnInt (L : ℕ) (p l : Fin L) : Integrable (fun z : Fin L → ℂ ↦ z p * star (z l))
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ)) := by
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) p l
private theorem cnVar (L : ℕ) (l : Fin L) : (∫ z : Fin L → ℂ, ‖z l‖ ^ 2
    ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ)) = 1 := by
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin L → ℂ) (Matrix.PosDef.one (n := Fin L) (R := ℂ)).posSemidef l
private theorem cnUnc (L : ℕ) {p l : Fin L} (hpl : p ≠ l) : (∫ z : Fin L → ℂ, z p * star (z l)
    ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ)) = 0 := by
  simpa [Matrix.one_apply_ne hpl] using integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin L → ℂ) (Matrix.PosDef.one (n := Fin L) (R := ℂ)).posSemidef p l
/-- Normalized second-moment identity under $\boldsymbol{\alpha} \sim
\mathcal{CN}(0, \mathbf{I}_L)$ without moment callbacks. -/
theorem expected_norm_sq_div_n_properComplexGaussian (fc B d lam : ℝ) {Nx Ny : ℕ} (hNx : 1 ≤ Nx)
    (hNy : 1 ≤ Ny) (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s) (τ θ φ : Fin L → ℝ)
    (s : Fin S) :
    (∫ z : Fin L → ℂ, ‖channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, z l, τ l, θ l, φ l⟩) s‖ ^ 2
        ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ)) /
      ((Nx * Ny : ℕ) : ℝ) = ∑ l : Fin L, β l s :=
  expected_norm_sq_div_n_eq_sum_beta (properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ))
    fc B d lam hNx hNy S L hβ τ θ φ (fun l z ↦ z l) (cnInt L) (cnVar L) (fun _ _ h ↦ cnUnc L h) s
/-- Expected MISO-OFDM capacity upper bound under $\boldsymbol{\alpha} \sim
\mathcal{CN}(0, \mathbf{I}_L)$ without moment callbacks. -/
theorem expected_channelCapacity_properComplexGaussian_le_idealCapacity (fc : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (d lam : ℝ) {Pt σnSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s)
    (τ θ φ : Fin L → ℝ) :
    ∫ z : Fin L → ℂ, channelCapacity B Pt σnSq (Nx * Ny) S (fun s ↦ flattenUPA Nx Ny
        (channelVec fc B d lam Nx Ny S L (fun l ↦ ⟨β l, z l, τ l, θ l, φ l⟩) s))
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ) ≤
      idealCapacity B Pt σnSq S L β :=
  expected_channelCapacity_channelVec_le_idealCapacity
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin L) (Fin L) ℂ)) fc hB d lam hPt hσ hNx hNy S L
    hβ τ θ φ (fun l z ↦ z l) (cnInt L) (cnVar L) fun _ _ h ↦ cnUnc L h
/-- Exact geometric-sum expression for the inner product of two ULA steering vectors. -/
theorem ulaSteeringVec_inner_eq_geom_sum (ω₁ ω₂ : ℝ) (M : ℕ) :
    inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M) =
      ∑ k ∈ Finset.range M, (Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ))) ^ k := by
  rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, ulaSteeringVec_apply, ulaSteeringVec_apply, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
/-- Geometric-series bound on the inner product of two ULA steering vectors whenever
$e^{i(\omega_1 - \omega_2)} \neq 1$. -/
theorem ulaSteeringVec_inner_norm_le {ω₁ ω₂ : ℝ}
    (hexp : Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ)) ≠ 1) (M : ℕ) :
    ‖inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M)‖ ≤
      2 / ‖Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ)) - 1‖ := by
  set z : ℂ := Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ))
  set q : ℂ := Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ))
  have hconj : star z = q := by
    simp only [z, q, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]; congr 1; push_cast; ring
  have hnorm_sub : ‖q - 1‖ = ‖z - 1‖ := by
    calc ‖q - 1‖ = ‖star z - star (1 : ℂ)‖ := by rw [hconj, star_one]
      _ = ‖z - 1‖ := by rw [← star_sub, norm_star]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hexp)
  have hq_ne : q ≠ 1 := fun hq ↦ by simp [hq] at hnorm_sub; linarith
  rw [ulaSteeringVec_inner_eq_geom_sum, geom_sum_eq hq_ne M, norm_div, hnorm_sub]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc ‖q ^ M - 1‖ ≤ ‖q ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_one, Complex.norm_exp_I_mul_ofReal (ω₂ - ω₁), one_pow]; norm_num
/-- Uniform geometric-series bound when $\omega_1 \neq \omega_2$ and $|\omega_1 - \omega_2| <
2\pi$. -/
theorem ulaSteeringVec_inner_norm_le_of_abs_sub_lt {ω₁ ω₂ : ℝ} (hneq : ω₁ ≠ ω₂)
    (hlt : |ω₁ - ω₂| < 2 * Real.pi) (M : ℕ) :
    ‖inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M)‖ ≤
      2 / ‖Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ)) - 1‖ := by
  refine ulaSteeringVec_inner_norm_le ?_ M; rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
  have him : ω₁ - ω₂ = (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn; simp [Complex.mul_im] at h; linarith
  have hn0 : n ≠ 0 := fun h0 ↦ hneq (sub_eq_zero.mp (by simpa [h0] using him))
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt; nlinarith [Real.pi_pos]
/-- 1D ULA asymptotic steering-vector orthogonality as $M \to \infty$. -/
theorem tendsto_ulaSteeringVec_inner_div {ω₁ ω₂ : ℝ}
    (hexp : Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ)) ≠ 1) :
    Filter.Tendsto (fun M : ℕ ↦ inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M) / (M : ℂ))
      Filter.atTop (nhds 0) := by
  have hle (M : ℕ) : ‖inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M) / (M : ℂ)‖ ≤
      (2 / ‖Complex.exp (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ)) - 1‖) / (M : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (ulaSteeringVec_inner_norm_le hexp M) (Nat.cast_nonneg M)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
/-- Horizontal spatial phase increment $\omega_x = \frac{2\pi d}{\lambda}\cos\theta\sin\phi$. -/
noncomputable def upaSpatialFreqX (d lam θ φ : ℝ) : ℝ :=
  2 * Real.pi * d / lam * Real.cos θ * Real.sin φ
theorem upaSpatialFreqX_def (d lam θ φ : ℝ) :
    upaSpatialFreqX d lam θ φ = 2 * Real.pi * d / lam * Real.cos θ * Real.sin φ := by rfl
/-- Vertical spatial phase increment $\omega_y = \frac{2\pi d}{\lambda}\sin\theta\sin\phi$. -/
noncomputable def upaSpatialFreqY (d lam θ φ : ℝ) : ℝ :=
  2 * Real.pi * d / lam * Real.sin θ * Real.sin φ
theorem upaSpatialFreqY_def (d lam θ φ : ℝ) :
    upaSpatialFreqY d lam θ φ = 2 * Real.pi * d / lam * Real.sin θ * Real.sin φ := by rfl
/-- The inner product of two 2D UPA steering vectors factors into horizontal and vertical ULA
inner products. -/
theorem upaSteeringVec_inner_eq_mul (d lam θ₁ φ₁ θ₂ φ₂ : ℝ) (Nx Ny : ℕ) :
    inner ℂ (upaSteeringVec d lam θ₁ φ₁ Nx Ny) (upaSteeringVec d lam θ₂ φ₂ Nx Ny) =
      inner ℂ (ulaSteeringVec (upaSpatialFreqX d lam θ₁ φ₁) Nx)
        (ulaSteeringVec (upaSpatialFreqX d lam θ₂ φ₂) Nx) *
      inner ℂ (ulaSteeringVec (upaSpatialFreqY d lam θ₁ φ₁) Ny)
        (ulaSteeringVec (upaSpatialFreqY d lam θ₂ φ₂) Ny) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
    upaSteeringVec_eq_kronecker d lam θ₁ φ₁ Nx Ny (i, j),
    upaSteeringVec_eq_kronecker d lam θ₂ φ₂ Nx Ny (i, j)]
  simp only [upaSpatialFreqX_def, upaSpatialFreqY_def, map_mul]; ring
private theorem norm_ulaSteeringVec_inner_div_le_one (ω₁ ω₂ : ℝ) (M : ℕ) :
    ‖inner ℂ (ulaSteeringVec ω₁ M) (ulaSteeringVec ω₂ M) / (M : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [norm_div, Complex.norm_natCast]; refine (div_le_one (Nat.cast_pos.mpr hM)).mpr ?_
    rw [ulaSteeringVec_inner_eq_geom_sum]
    calc ‖∑ k ∈ Finset.range M, (Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ))) ^ k‖
        ≤ ∑ k ∈ Finset.range M, ‖(Complex.exp (Complex.I * ((ω₂ - ω₁ : ℝ) : ℂ))) ^ k‖ :=
          norm_sum_le _ _
      _ = (M : ℝ) := by
          rw [Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]]; simp
/-- 2D UPA asymptotic steering-vector orthogonality as $(N_x, N_y) \to (\infty, \infty)$ when
either horizontal or vertical spatial frequency differs modulo $2\pi$. -/
theorem tendsto_upaSteeringVec_inner_div {d lam θ₁ φ₁ θ₂ φ₂ : ℝ}
    (hfreq : Complex.exp (Complex.I *
        ((upaSpatialFreqX d lam θ₁ φ₁ - upaSpatialFreqX d lam θ₂ φ₂ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I *
        ((upaSpatialFreqY d lam θ₁ φ₁ - upaSpatialFreqY d lam θ₂ φ₂ : ℝ) : ℂ)) ≠ 1) :
    Filter.Tendsto (fun N : ℕ × ℕ ↦
      inner ℂ (upaSteeringVec d lam θ₁ φ₁ N.1 N.2) (upaSteeringVec d lam θ₂ φ₂ N.1 N.2) /
        ((N.1 * N.2 : ℕ) : ℂ)) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hfact (N : ℕ × ℕ) : ‖inner ℂ (upaSteeringVec d lam θ₁ φ₁ N.1 N.2)
        (upaSteeringVec d lam θ₂ φ₂ N.1 N.2) / ((N.1 * N.2 : ℕ) : ℂ)‖ =
      ‖inner ℂ (ulaSteeringVec (upaSpatialFreqX d lam θ₁ φ₁) N.1)
          (ulaSteeringVec (upaSpatialFreqX d lam θ₂ φ₂) N.1) / (N.1 : ℂ)‖ *
      ‖inner ℂ (ulaSteeringVec (upaSpatialFreqY d lam θ₁ φ₁) N.2)
          (ulaSteeringVec (upaSpatialFreqY d lam θ₂ φ₂) N.2) / (N.2 : ℂ)‖ := by
    rw [upaSteeringVec_inner_eq_mul, Nat.cast_mul, mul_div_mul_comm, norm_mul]
  rcases hfreq with hx | hy
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_ulaSteeringVec_inner_div hx)).comp
        (Filter.tendsto_fst (g := Filter.atTop)))
    rw [hfact N]; exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_ulaSteeringVec_inner_div_le_one _ _ N.2)
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_ulaSteeringVec_inner_div hy)).comp
        (Filter.tendsto_snd (f := Filter.atTop)))
    rw [hfact N]; exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_ulaSteeringVec_inner_div_le_one _ _ N.1)
/-- Single-realization 2D UPA spatial-average convergence: when distinct paths have distinct
horizontal or vertical spatial frequencies modulo $2\pi$, $\frac{1}{N_x N_y}
\Vert\mathbf{h}_m[s]\Vert_2^2 \to \sum_{l=0}^{L-1} \beta_{m,l}[s]\lvert\alpha_{m,l}\rvert^2$. -/
theorem tendsto_channelVec_norm_sq_div (fc B d lam : ℝ) (S L : ℕ)
    {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s) (α : Fin L → ℂ) (τ θ φ : Fin L → ℝ)
    (hfreq : ∀ l p : Fin L, l ≠ p → Complex.exp (Complex.I *
        ((upaSpatialFreqX d lam (θ l) (φ l) - upaSpatialFreqX d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I *
        ((upaSpatialFreqY d lam (θ l) (φ l) - upaSpatialFreqY d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1)
    (s : Fin S) : Filter.Tendsto (fun N : ℕ × ℕ ↦
      ‖channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s‖ ^ 2 /
        ((N.1 * N.2 : ℕ) : ℝ)) (Filter.atTop ×ˢ Filter.atTop)
      (nhds (∑ l : Fin L, β l s * ‖α l‖ ^ 2)) := by
  classical
  have hsum : ∀ N : ℕ × ℕ, ‖channelVec fc B d lam N.1 N.2 S L
      (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s‖ ^ 2 / ((N.1 * N.2 : ℕ) : ℝ) = ∑ l : Fin L,
        ∑ p : Fin L, Complex.reCLM (channelPairCoeff fc B d lam N.1 N.2 S L β τ θ φ s l p *
          (α p * star (α l))) / ((N.1 * N.2 : ℕ) : ℝ) := by
    intro N; rw [channelVec_norm_sq_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_div _ _ _
  simp_rw [hsum]; refine tendsto_sum_finset _ _ fun l _ ↦ ?_
  rw [show β l s * ‖α l‖ ^ 2 = ∑ p : Fin L, if p = l then β l s * ‖α l‖ ^ 2 else 0 by
    simp [Finset.sum_ite_eq']]
  refine tendsto_sum_finset _ _ fun p _ ↦ ?_; split_ifs with hpl
  · subst hpl; refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)]
      with N ⟨hNx, hNy⟩
    have hK := channelPairCoeff_diag fc B d lam N.1 N.2 S L (hβ p s) τ θ φ
    have hpos : (0 : ℝ) < ((N.1 * N.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega))
    rw [hK, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.reCLM_apply, Complex.ofReal_re, mul_assoc, mul_div_cancel_left₀ _ hpos.ne']
  · set c₀ : ℂ := (Real.sqrt (β p s) : ℂ) * (Real.sqrt (β l s) : ℂ) * subcarrierPhaseVec fc B
      (τ p) S s * star (subcarrierPhaseVec fc B (τ l) S s) * (α p * star (α l))
    have hrew : ∀ N : ℕ × ℕ, Complex.reCLM (channelPairCoeff fc B d lam N.1 N.2 S L β τ θ φ s l p *
        (α p * star (α l))) / ((N.1 * N.2 : ℕ) : ℝ) = Complex.reCLM (c₀ *
          (inner ℂ (upaSteeringVec d lam (θ l) (φ l) N.1 N.2)
            (upaSteeringVec d lam (θ p) (φ p) N.1 N.2) / ((N.1 * N.2 : ℕ) : ℂ))) := by
      intro N
      have hmul : channelPairCoeff fc B d lam N.1 N.2 S L β τ θ φ s l p * (α p * star (α l)) =
          c₀ * inner ℂ (upaSteeringVec d lam (θ l) (φ l) N.1 N.2)
            (upaSteeringVec d lam (θ p) (φ p) N.1 N.2) := by simp only [channelPairCoeff, c₀]; ring
      rw [hmul, Complex.reCLM_apply, Complex.reCLM_apply, ← mul_div_assoc,
        ← Complex.ofReal_natCast (N.1 * N.2), Complex.div_ofReal_re]
    simp_rw [hrew]
    have hlim := (tendsto_upaSteeringVec_inner_div (hfreq l p (Ne.symm hpl))).const_mul c₀
    rw [mul_zero] at hlim
    have hre := (Complex.reCLM.continuous.tendsto 0).comp hlim
    rw [Complex.reCLM.map_zero] at hre; exact hre

/-- Single-realization asymptotic MISO-OFDM capacity convergence: when distinct paths
have distinct horizontal or vertical spatial frequencies modulo $2\pi$, `channelCapacity` converges
to the incoherent multipath sum capacity
$B \sum_{s=1}^S \log_2\bigl(1 + \frac{P_{\mathrm{t}}}{\sigma_{\mathrm{n}}^2}\sum_{l=0}^{L-1}
\beta_{m,l}[s]\lvert\alpha_{m,l}\rvert^2\bigr)$ as $(N_x, N_y) \to (\infty, \infty)$. -/
theorem tendsto_channelCapacity_channelVec (fc B d lam : ℝ) {Pt σnSq : ℝ} (hPt : 0 ≤ Pt)
    (hσ : 0 < σnSq) (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s) (α : Fin L → ℂ)
    (τ θ φ : Fin L → ℝ)
    (hfreq : ∀ l p : Fin L, l ≠ p → Complex.exp (Complex.I *
        ((upaSpatialFreqX d lam (θ l) (φ l) - upaSpatialFreqX d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I *
        ((upaSpatialFreqY d lam (θ l) (φ l) - upaSpatialFreqY d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1) :
    Filter.Tendsto (fun N : ℕ × ℕ ↦
      channelCapacity B Pt σnSq (N.1 * N.2) S (fun s ↦ flattenUPA N.1 N.2
        (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (B * ∑ s : Fin S,
        Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l s * ‖α l‖ ^ 2))) := by
  simp only [channelCapacity_def]
  refine tendsto_const_nhds.mul (tendsto_sum_finset _ _ fun s _ ↦ ?_)
  have hnorm := tendsto_channelVec_norm_sq_div fc B d lam S L hβ α τ θ φ hfreq s
  have harg : Filter.Tendsto (fun N : ℕ × ℕ ↦
      1 + Pt / ((N.1 * N.2 : ℕ) : ℝ) / σnSq *
        ‖flattenUPA N.1 N.2
          (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)‖ ^ 2)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (1 + Pt / σnSq * ∑ l : Fin L, β l s * ‖α l‖ ^ 2)) := by
    have hrew : ∀ N : ℕ × ℕ,
        1 + Pt / ((N.1 * N.2 : ℕ) : ℝ) / σnSq *
          ‖flattenUPA N.1 N.2
            (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)‖ ^ 2 =
        1 + (Pt / σnSq) *
          (‖channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s‖ ^ 2 /
            ((N.1 * N.2 : ℕ) : ℝ)) := by
      intro N
      rw [norm_flattenUPA]
      ring
    simp_rw [hrew]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hnorm)
  have hpos : 0 < 1 + Pt / σnSq * ∑ l : Fin L, β l s * ‖α l‖ ^ 2 := by
    have hsum_nn : 0 ≤ ∑ l : Fin L, β l s * ‖α l‖ ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hβ l s) (sq_nonneg _)
    linarith [mul_nonneg (div_nonneg hPt hσ.le) hsum_nn]
  have hlog : Filter.Tendsto (fun N : ℕ × ℕ ↦
      Real.logb 2 (1 + Pt / (((N.1 * N.2 : ℕ) : ℝ) * σnSq) *
        ‖flattenUPA N.1 N.2
          (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)‖ ^ 2))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (Real.logb 2 (1 + Pt / σnSq * ∑ l : Fin L, β l s * ‖α l‖ ^ 2))) := by
    have hrew2 : ∀ N : ℕ × ℕ,
        1 + Pt / (((N.1 * N.2 : ℕ) : ℝ) * σnSq) *
          ‖flattenUPA N.1 N.2
            (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)‖ ^ 2 =
        1 + Pt / ((N.1 * N.2 : ℕ) : ℝ) / σnSq *
          ‖flattenUPA N.1 N.2
            (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)‖ ^ 2 := by
      intro N
      rw [div_div]
    simp_rw [hrew2, Real.logb]
    exact ((Real.continuousAt_log hpos.ne').tendsto.comp harg).div_const (Real.log 2)
  exact hlog

/-- When every path has unit-modulus fading $\lvert\alpha_{m,l}\rvert = 1$ and distinct paths
have distinct spatial frequencies modulo $2\pi$, `channelCapacity` converges to
`idealCapacity B Pt σnSq S L β` as $(N_x, N_y) \to (\infty, \infty)$. -/
theorem tendsto_channelCapacity_channelVec_unit_fading (fc B d lam : ℝ) {Pt σnSq : ℝ}
    (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) (S L : ℕ) {β : Fin L → Fin S → ℝ} (hβ : ∀ l s, 0 ≤ β l s)
    {α : Fin L → ℂ} (hα : ∀ l : Fin L, ‖α l‖ = 1) (τ θ φ : Fin L → ℝ)
    (hfreq : ∀ l p : Fin L, l ≠ p → Complex.exp (Complex.I *
        ((upaSpatialFreqX d lam (θ l) (φ l) - upaSpatialFreqX d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I *
        ((upaSpatialFreqY d lam (θ l) (φ l) - upaSpatialFreqY d lam (θ p) (φ p) : ℝ) : ℂ)) ≠ 1) :
    Filter.Tendsto (fun N : ℕ × ℕ ↦
      channelCapacity B Pt σnSq (N.1 * N.2) S (fun s ↦ flattenUPA N.1 N.2
        (channelVec fc B d lam N.1 N.2 S L (fun l ↦ ⟨β l, α l, τ l, θ l, φ l⟩) s)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds (idealCapacity B Pt σnSq S L β)) := by
  have h := tendsto_channelCapacity_channelVec fc B d lam hPt hσ S L hβ α τ θ φ hfreq
  simpa [idealCapacity_def, hα] using h

end Papers.arxiv_2607_09795
