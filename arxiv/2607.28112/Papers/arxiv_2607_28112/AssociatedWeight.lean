module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.LogConvexAndMatrices
public import Papers.arxiv_2607_28112.WeightComparison
public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Associated Weight Functions, Counting Representation, and Komatsu Lemma 4.1

Formalizes $\omega_{\mathbf{M}}$ (`\eqref{assoweightfct}`), `\eqref{217entire}`, counting function
$\Sigma_m$ (`\eqref{counting}`), `\eqref{assointrepr}`, and Komatsu Lemma 4.1.

## Main declarations

- `assocFunEReal`, `assocFun`, `assocFun1D`, `assocFun1D_eq_ultradiff_assocWeight`,
  `assocFun1D_continuousOn_Ici`, `tendsto_assocFun_cocompact`, `assocFun_scaleSeq`.
- `countingFun`, `le_countingFun_iff`, `assocFun1D_eq_sum_countingFun`,
  `assocFun1D_eq_integral_countingFun`, `isNonQuasianalytic1D_iff_hasOmegaNQ`.

## Source correspondence & errata
`Convolvedweights.tex`. Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset MeasureTheory Set MultiIndex Real intervalIntegral
open scoped Topology ENNReal

/-! ### Associated Weight Functions -/

section AssocDefs
variable {d : ℕ} (M : MultiIndex d → ℝ) (t : Fin d → ℝ) (m : ℕ → ℝ)
/-- Extended-real associated weight $\omega_{\mathbf{M}}(t)$ (`\eqref{assoweightfct}`). -/
noncomputable def assocFunEReal : EReal := ⨆ α : MultiIndex d,
  if monomial (fun i ↦ |t i|) α = 0 then (⊥ : EReal)
  else ((log (M 0 * |monomial t α| / M α) : ℝ) : EReal)
theorem assocFunEReal_def : assocFunEReal M t = ⨆ α : MultiIndex d,
    if monomial (fun i ↦ |t i|) α = 0 then (⊥ : EReal)
    else ((log (M 0 * |monomial t α| / M α) : ℝ) : EReal) := by rfl
/-- Real-valued associated weight function $\omega_{\mathbf{M}}(t)$. -/
noncomputable def assocFun : ℝ := (assocFunEReal M t).toReal
theorem assocFun_def : assocFun M t = (assocFunEReal M t).toReal := by rfl
/-- One-dimensional associated weight function $\omega_m(t)$ via `isotropicLift`. -/
noncomputable def assocFun1D (x : ℝ) : ℝ := assocFun (isotropicLift (d := 1) m) (fun _ ↦ x)
theorem assocFun1D_def (x : ℝ) :
    assocFun1D m x = assocFun (isotropicLift (d := 1) m) (fun _ ↦ x) := by rfl
/-- Nonnegativity of `assocFunEReal M t`. -/
theorem assocFunEReal_nonneg : (0 : EReal) ≤ assocFunEReal M t :=
  le_iSup_of_le 0 (by by_cases h0 : M 0 = 0 <;> simp [h0])
/-- Nonnegativity of `assocFun M t`. -/
theorem assocFun_nonneg : 0 ≤ assocFun M t := EReal.toReal_nonneg (assocFunEReal_nonneg M t)
/-- Nonnegativity of `assocFun1D m x`. -/
theorem assocFun1D_nonneg (x : ℝ) : 0 ≤ assocFun1D m x := assocFun_nonneg _ _
/-- Invariance of `assocFunEReal` under coordinatewise absolute values. -/
theorem assocFunEReal_abs : assocFunEReal M (fun i ↦ |t i|) = assocFunEReal M t := by
  simp only [assocFunEReal_def, ← abs_monomial, abs_abs]
/-- Invariance of `assocFun` under coordinatewise absolute values. -/
theorem assocFun_abs : assocFun M (fun i ↦ |t i|) = assocFun M t := by
  simp only [assocFun_def, assocFunEReal_abs]
@[simp, grind =] theorem assocFun1D_abs (x : ℝ) : assocFun1D m |x| = assocFun1D m x := by
  simpa only [assocFun1D_def] using assocFun_abs (isotropicLift (d := 1) m) (fun _ ↦ x)
/-- Symmetry $\omega_m(-x) = \omega_m(x)$ of `assocFun1D`. -/
theorem assocFun1D_neg (x : ℝ) : assocFun1D m (-x) = assocFun1D m x := by
  rw [← assocFun1D_abs, abs_neg, assocFun1D_abs]
@[simp, grind =] theorem assocFunEReal_zero : assocFunEReal M 0 = 0 := by
  refine le_antisymm (iSup_le fun α ↦ ?_) (assocFunEReal_nonneg M 0); by_cases hα : α = 0
  · subst hα; by_cases h0 : M 0 = 0 <;> simp [h0]
  · rw [show (fun i : Fin d ↦ |(0 : Fin d → ℝ) i|) = 0 by ext; simp,
      monomial_zero_left α, ite_eq_right hα]; simp
@[simp, grind =] theorem assocFun_zero : assocFun M 0 = 0 := by simp [assocFun_def]
@[simp, grind =] theorem assocFun1D_zero : assocFun1D m 0 = 0 := by
  rw [assocFun1D_def, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, assocFun_zero]
end AssocDefs

private lemma wpos {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) (α : MultiIndex d) :
    0 < M α := isPosSeq_iff.mp (isWeightSeq_iff.mp hM).1 α
/-- Eventual exponential lower bound $B^{|\alpha|} \le M_\alpha$ for every weight sequence `M`. -/
theorem exists_pow_le_of_isWeightSeq {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) {B : ℝ}
    (hB : 0 ≤ B) : ∃ K : ℕ, ∀ α : MultiIndex d, max K 1 ≤ α.degree → B ^ α.degree ≤ M α := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_comap.mp (atTopDegree_def d ▸
    tendsto_atTop.mp (isWeightSeq_iff.mp hM).2 B))
  refine ⟨K, fun α _ ↦ ?_⟩; have hp : (0 : ℝ) < α.degree := Nat.cast_pos.mpr (by omega)
  simpa [← rpow_mul (wpos hM α).le, inv_mul_cancel₀ hp.ne'] using
    rpow_le_rpow hB (hK α.degree (by omega) α rfl) hp.le
private lemma tendsto_const_inv_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using Tendsto.rpow tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc.ne')

/-- Finiteness of `assocFunEReal M t` for every anisotropic weight sequence `M`. -/
theorem assocFunEReal_lt_top {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (t : Fin d → ℝ) : assocFunEReal M t < ⊤ := by
  let B : ℝ := 1 + ∑ i : Fin d, |t i|
  obtain ⟨K, hK⟩ := exists_pow_le_of_isWeightSeq hM (by positivity : 0 ≤ B)
  let S : Finset (MultiIndex d) := iicFinset (fun _ ↦ max K 1)
  refine lt_of_le_of_lt (iSup_le fun α ↦ ?_) (EReal.coe_lt_top (max (log (M 0))
    (S.sup' ⟨0, zero_mem_iicFinset _⟩ fun α ↦ log (M 0 * |monomial t α| / M α))))
  split_ifs with h0; · exact bot_le
  rw [EReal.coe_le_coe_iff]; by_cases hd : max K 1 ≤ α.degree
  · have hm : |monomial t α| ≤ B ^ α.degree := by
      rw [abs_monomial, monomial_def, degree_def, ← prod_pow_eq_pow_sum]
      exact prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ pow_le_pow_left₀
        (abs_nonneg _) ((single_le_sum (f := fun j ↦ |t j|) (fun _ _ ↦ abs_nonneg _)
          (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)) _
    have hp : 0 < |monomial t α| := abs_pos.mpr (by rwa [← abs_ne_zero, abs_monomial])
    exact (log_le_log (div_pos (mul_pos (wpos hM 0) hp) (wpos hM α)) ((div_le_iff₀ (wpos hM α)
      ).mpr (mul_le_mul_of_nonneg_left (hm.trans (hK α hd)) (wpos hM 0).le))).trans
      (le_max_left _ _)
  · exact (le_sup' (fun β ↦ log (M 0 * |monomial t β| / M β)) (mem_iicFinset_iff.mpr fun i ↦
      (apply_le_degree α i).trans (by omega))).trans (le_max_right _ _)
/-- Embedding identity `((assocFun M t : ℝ) : EReal) = assocFunEReal M t`. -/
theorem coe_assocFun_eq_assocFunEReal {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (t : Fin d → ℝ) : ((assocFun M t : ℝ) : EReal) = assocFunEReal M t :=
  EReal.coe_toReal (assocFunEReal_lt_top hM t).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (assocFunEReal_nonneg M t)).ne'
/-- Every nonvanishing monomial term is bounded above by `assocFun M t`. -/
theorem le_assocFun {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) (t : Fin d → ℝ)
    {α : MultiIndex d} (hmon : monomial (fun i ↦ |t i|) α ≠ 0) :
    log (M 0 * |monomial t α| / M α) ≤ assocFun M t := by
  rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hM, assocFunEReal_def]
  exact le_iSup_of_le α (by simp [hmon])
/-- Exponential form $M_0 |t^\alpha| / M_\alpha \le \exp(\omega_{\mathbf{M}}(t))$. -/
theorem mul_abs_monomial_div_le_exp_assocFun {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (t : Fin d → ℝ) (α : MultiIndex d) : M 0 * |monomial t α| / M α ≤ exp (assocFun M t) := by
  by_cases hmon : monomial (fun i ↦ |t i|) α = 0
  · rw [abs_monomial, hmon, mul_zero, zero_div]; exact (exp_pos _).le
  · have hp : 0 < |monomial t α| := abs_pos.mpr (by rwa [← abs_ne_zero, abs_monomial])
    simpa only [exp_log (div_pos (mul_pos (wpos hM 0) hp) (wpos hM α))] using
      exp_le_exp.mpr (le_assocFun hM t hmon)
/-- Extended-real comparison between associated weights under $M_\alpha \le C_0 h^{|\alpha|}
N_\alpha$. -/
theorem assocFunEReal_le_mul {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) {h C₀ : ℝ} (hh : 0 < h) (hC₀ : 0 < C₀)
    (hb : ∀ α : MultiIndex d, M α ≤ C₀ * h ^ α.degree * N α) (t : Fin d → ℝ) :
    assocFunEReal N t ≤ assocFunEReal M (h • t) + ((log (C₀ * N 0 / M 0) : ℝ) : EReal) := by
  rw [isPosSeq_iff] at hN; rw [← coe_assocFun_eq_assocFunEReal hM, ← EReal.coe_add]
  refine iSup_le fun α ↦ ?_; split_ifs with h0; · exact bot_le
  rw [EReal.coe_le_coe_iff]
  have hm : 0 < |monomial t α| := abs_pos.mpr (by rwa [← abs_ne_zero, abs_monomial])
  have hht : 0 < |monomial (h • t) α| := by
    rw [abs_monomial_smul, abs_of_pos hh]; exact mul_pos (pow_pos hh _) hm
  have hlog := log_le_log (div_pos (mul_pos (hN 0) hm) (hN α)) (show
      N 0 * |monomial t α| / N α ≤ (C₀ * N 0 / M 0) * (M 0 * |monomial (h • t) α| / M α) by
    rw [abs_monomial_smul, abs_of_pos hh, div_le_iff₀ (hN α)]
    exact (le_of_eq (by field_simp [(wpos hM α).ne'])).trans ((mul_le_mul_of_nonneg_left (hb α)
      (div_nonneg (mul_nonneg (hN 0).le hm.le) (wpos hM α).le)).trans_eq
      (by field_simp [(wpos hM 0).ne', (wpos hM α).ne'])))
  rw [log_mul (div_pos (mul_pos hC₀ (hN 0)) (wpos hM 0)).ne'
    (div_pos (mul_pos (wpos hM 0) hht) (wpos hM α)).ne'] at hlog
  linarith [le_assocFun hM (h • t) (by rw [← abs_monomial]; exact hht.ne')]
/-- Order reversal of `assocFun` with offset $\log(N_0 / M_0)$ under $M \le N$. -/
theorem assocFun_le_of_le_log {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hle : ∀ α, M α ≤ N α) (t : Fin d → ℝ) :
    assocFun N t ≤ assocFun M t + log (N 0 / M 0) := by
  have hE := assocFunEReal_le_mul hM hN zero_lt_one zero_lt_one (fun α ↦ by simpa using hle α) t
  rw [one_smul, one_mul, ← coe_assocFun_eq_assocFunEReal hM, ← EReal.coe_add] at hE
  rwa [← EReal.coe_le_coe_iff, assocFun_def, EReal.coe_toReal (lt_of_le_of_lt hE
    (EReal.coe_lt_top _)).ne (lt_of_lt_of_le EReal.bot_lt_zero (assocFunEReal_nonneg N t)).ne']
/-- Order reversal of `assocFun`: if $M \le N$ and $M_0 = N_0$, then $\omega_N \le \omega_M$. -/
theorem assocFun_le_of_le {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M) (hN : IsPosSeq N)
    (hle : ∀ α, M α ≤ N α) (h0 : M 0 = N 0) (t : Fin d → ℝ) : assocFun N t ≤ assocFun M t := by
  simpa [h0, (isPosSeq_iff.mp hN 0).ne'] using assocFun_le_of_le_log hM hN hle t
/-- Monotonicity of `assocFun M` on $[0, +\infty)^d$. -/
theorem assocFun_monoOn {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) :
    MonotoneOn (assocFun M) {t : Fin d → ℝ | ∀ i, 0 ≤ t i} := fun s hs t ht hst ↦ by
  rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hM,
    coe_assocFun_eq_assocFunEReal hM, assocFunEReal_def, assocFunEReal_def]
  refine iSup_le fun α ↦ ?_; by_cases hs0 : monomial (fun i ↦ |s i|) α = 0; · simp [hs0]
  have hle : monomial (fun i ↦ |s i|) α ≤ monomial (fun i ↦ |t i|) α := prod_le_prod₀
    (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ by
      dsimp only; rw [abs_of_nonneg (hs i), abs_of_nonneg (ht i)]
      exact pow_le_pow_left₀ (hs i) (hst i) _
  have hsp : 0 < monomial (fun i ↦ |s i|) α := by
    rw [← abs_monomial]; exact abs_pos.mpr (by rwa [← abs_ne_zero, abs_monomial])
  refine le_iSup_of_le α ?_
  simp only [hs0, ↓reduceIte, (lt_of_lt_of_le hsp hle).ne', EReal.coe_le_coe_iff, abs_monomial]
  exact log_le_log (div_pos (mul_pos (wpos hM 0) hsp) (wpos hM α))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (wpos hM 0).le) (wpos hM α).le)
/-- Coercive growth $\lim_{|t| \to +\infty} \omega_{\mathbf{M}}(t) = +\infty$ for $d > 0$. -/
theorem tendsto_assocFun_cocompact {d : ℕ} (hd : 0 < d) {M : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) : Tendsto (assocFun M) (cocompact (Fin d → ℝ)) atTop := by
  rw [tendsto_atTop]; intro B
  let mx : ℝ := univ.sup' ⟨⟨0, hd⟩, mem_univ _⟩ fun i ↦ M (Pi.single i 1) / M 0
  have hmx : 0 < mx := lt_of_lt_of_le (div_pos (wpos hM _) (wpos hM 0))
    (le_sup' (fun i ↦ M (Pi.single i 1) / M 0) (mem_univ ⟨0, hd⟩))
  refine mem_cocompact.mpr ⟨Set.univ.pi fun _ ↦ Icc (-(exp B * mx)) (exp B * mx),
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun t ht ↦ ?_⟩
  rw [mem_compl_iff, Set.mem_pi] at ht; push Not at ht; obtain ⟨i, _, hi⟩ := ht
  have hR : exp B * mx < |t i| := (Set.mem_Icc.not.mp hi |> not_and_or.mp).elim
    (fun h ↦ by linarith [neg_le_abs (t i)]) (fun h ↦ (not_le.mp h).trans_le (le_abs_self _))
  have hdiv : exp B ≤ M 0 * |monomial t (Pi.single i 1 : MultiIndex d)| / M (Pi.single i 1) := by
    rw [abs_monomial, monomial_single, pow_one, show M 0 * |t i| / M (Pi.single i 1) =
        |t i| / (M (Pi.single i 1) / M 0) by field_simp [(wpos hM 0).ne', (wpos hM _).ne'],
      le_div_iff₀ (div_pos (wpos hM _) (wpos hM 0))]
    exact (mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ M (Pi.single j 1) / M 0) (mem_univ i))
      (exp_pos B).le).trans hR.le
  exact ((log_exp B).symm.trans_le (log_le_log (exp_pos B) hdiv)).trans (le_assocFun hM t (by
    simpa [monomial_single] using (lt_trans (mul_pos (exp_pos B) hmx) hR).ne'))
/-- Scaling invariance `\eqref{217entire}` in $\overline{\mathbb{R}}$. -/
theorem assocFunEReal_scaleSeq {d : ℕ} (M : MultiIndex d → ℝ) {c : ℝ} (hc : 0 < c)
    (t : Fin d → ℝ) : assocFunEReal (scaleSeq M c) t = assocFunEReal M (c⁻¹ • t) := by
  simp only [assocFunEReal_def]; refine iSup_congr fun α ↦ ?_
  have hz : monomial (fun i ↦ |t i|) α = 0 ↔ monomial (fun i ↦ |(c⁻¹ • t) i|) α = 0 := by
    rw [show monomial (fun i ↦ |(c⁻¹ • t) i|) α = (c⁻¹) ^ α.degree * monomial (fun i ↦ |t i|) α by
      rw [← abs_monomial, abs_monomial_smul, abs_of_pos (inv_pos.mpr hc), abs_monomial],
      mul_eq_zero, or_iff_right (pow_pos (inv_pos.mpr hc) _).ne']
  by_cases h : monomial (fun i ↦ |t i|) α = 0; · simp only [h, hz.mp h, ↓reduceIte]
  simp only [h, ↓reduceIte, mt hz.mpr h]; congr 2
  rw [scaleSeq_zero, scaleSeq_def, abs_monomial_smul, abs_of_pos (inv_pos.mpr hc), inv_pow]
  field_simp [(pow_pos hc α.degree).ne']
/-- Scaling invariance `\eqref{217entire}`: $\omega_{\mathbf{M}^c}(t) = \omega(t/c)$. -/
theorem assocFun_scaleSeq {d : ℕ} (M : MultiIndex d → ℝ) {c : ℝ} (hc : 0 < c) (t : Fin d → ℝ) :
    assocFun (scaleSeq M c) t = assocFun M (c⁻¹ • t) := by
  simp only [assocFun_def, assocFunEReal_scaleSeq M hc]
/-- Every term $\log(m_0 |t|^p / m_p)$ is bounded above by `assocFun1D m t` for $t \ne 0$. -/
theorem le_assocFun1D {m : ℕ → ℝ} (hm : IsWeightSeq1D m) {t : ℝ} (ht : t ≠ 0) (p : ℕ) :
    log (m 0 * |t| ^ p / m p) ≤ assocFun1D m t := by
  simpa [assocFun1D_def, isotropicLift_apply, degree_def, monomial_def, abs_pow] using
    le_assocFun (isWeightSeq_isotropicLift_iff (d := 1).mpr hm) (fun _ ↦ t) (α := fun _ ↦ p)
      (by simp [monomial_def, ht])
/-- 1D supremum representation of `assocFun1D m t` for $t \ne 0$. -/
theorem assocFun1D_eq_sSup {m : ℕ → ℝ} (hm : IsWeightSeq1D m) {t : ℝ} (ht : t ≠ 0) :
    assocFun1D m t = sSup (Set.range fun p : ℕ ↦ log (m 0 * |t| ^ p / m p)) := by
  have hbd : BddAbove (Set.range fun p : ℕ ↦ log (m 0 * |t| ^ p / m p)) :=
    ⟨assocFun1D m t, by rintro _ ⟨p, rfl⟩; exact le_assocFun1D hm ht p⟩
  refine le_antisymm ?_
    (csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact le_assocFun1D hm ht p))
  rw [← EReal.coe_le_coe_iff, assocFun1D_def, coe_assocFun_eq_assocFunEReal
    (isWeightSeq_isotropicLift_iff (d := 1).mpr hm), assocFunEReal_def]
  refine iSup_le fun α ↦ ?_; split_ifs with h0; · exact bot_le
  rw [EReal.coe_le_coe_iff]
  simpa [isotropicLift_apply, degree_def, monomial_def, abs_pow] using le_csSup hbd ⟨α 0, rfl⟩
/-- Equivalence with `Ultradifferentiable.assocWeight m t` when $m_0 = 1$ and $0 \le t$. -/
theorem assocFun1D_eq_ultradiff_assocWeight {m : ℕ → ℝ} (h0 : m 0 = 1) (hm : IsWeightSeq1D m)
    {t : ℝ} (ht : 0 ≤ t) : assocFun1D m t = Ultradifferentiable.assocWeight m t := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · rw [assocFun1D_zero, Ultradifferentiable.assocWeight_def]; symm
    refine le_antisymm (ciSup_le fun k ↦ by rcases k with _ | k <;> simp [h0]) ?_
    simpa [h0] using le_ciSup (f := fun k : ℕ ↦ log ((0 : ℝ) ^ k / m k))
      ⟨0, by rintro _ ⟨k, rfl⟩; rcases k with _ | k <;> simp [h0]⟩ 0
  · rw [assocFun1D_eq_sSup hm htp.ne', Ultradifferentiable.assocWeight_def, abs_of_pos htp]
    simp [h0, iSup]
/-- Monotonicity of `assocFun1D m` on $[0, +\infty)$. -/
theorem assocFun1D_monoOn_Ici {m : ℕ → ℝ} (hm : IsWeightSeq1D m) :
    MonotoneOn (assocFun1D m) (Ici 0) := fun _ hs _ ht hst ↦ by
  simpa only [assocFun1D_def] using
    assocFun_monoOn (isWeightSeq_isotropicLift_iff.mpr hm) (fun _ ↦ hs) (fun _ ↦ ht) fun _ ↦ hst
/-- Continuity of `assocFun1D m` on $[0, +\infty)$. -/
theorem assocFun1D_continuousOn_Ici {m : ℕ → ℝ} (hm : IsWeightSeq1D m) :
    ContinuousOn (assocFun1D m) (Ici 0) := by
  have hP := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm).1; intro t₀ ht₀; let R := t₀ + 1
  obtain ⟨P, hPt⟩ := tendsto_atTop_atTop.mp (isWeightSeq1D_iff.mp hm).2 (R * max (m 0) 1)
  let f : ℕ → ℝ → ℝ := fun p t ↦ log (max 1 (m 0 * t ^ p / m p))
  have h0m : 0 ∈ range (P + 1) := mem_range.mpr (Nat.succ_pos P)
  have hsc : Continuous (fun t ↦ (range (P + 1)).sup' ⟨0, h0m⟩ fun p ↦ f p t) :=
    Continuous.finset_sup'_apply ⟨0, h0m⟩ fun p _ ↦ Continuous.log (continuous_const.max
      ((continuous_const.mul (continuous_id.pow p)).div_const (m p)))
      fun _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have hc : ContinuousOn (assocFun1D m) (Icc 0 R) := hsc.continuousOn.congr fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · rw [assocFun1D_zero]; symm; refine le_antisymm (sup'_le _ _ fun p _ ↦ ?_)
        ((by simp [f, (hP 0).ne'] : 0 ≤ f 0 0).trans (le_sup' (fun p ↦ f p 0) h0m))
      rcases p with _ | p <;> simp [f, (hP 0).ne']
    · refine le_antisymm ?_ (sup'_le _ _ fun p _ ↦ by
        dsimp only [f]; by_cases h1 : m 0 * t ^ p / m p ≤ 1
        · rw [max_eq_left h1, log_one]; exact assocFun1D_nonneg m t
        · rw [max_eq_right (le_of_not_ge h1)]
          exact (le_assocFun1D hm htp.ne' p).trans_eq' (by simp [abs_of_pos htp]))
      rw [assocFun1D_eq_sSup hm htp.ne']; refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩; by_cases hp : p ≤ P
      · exact (log_le_log (div_pos (mul_pos (hP 0) (pow_pos (abs_pos.mpr htp.ne') p)) (hP p))
          (by rw [abs_of_pos htp]; exact le_max_right _ _)).trans
          (le_sup' (fun q ↦ f q t) (mem_range.mpr (Nat.lt_succ_of_le hp)))
      · have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hpw : (R * max (m 0) 1) ^ p ≤ m p := by
          simpa [← rpow_mul (hP p).le, inv_mul_cancel₀ hpp.ne'] using rpow_le_rpow
            (mul_nonneg (by linarith [mem_Ici.mp ht₀]) (by positivity)) (hPt p (by omega)) hpp.le
        have hle1 : m 0 * |t| ^ p / m p ≤ 1 := by
          rw [mul_comm R, mul_pow] at hpw; rw [abs_of_pos htp, div_le_one (hP p)]
          exact (mul_le_mul ((le_max_left (m 0) 1).trans (le_self_pow₀ (le_max_right (m 0) 1)
            (by omega))) (pow_le_pow_left₀ htp.le ht.2 p) (pow_nonneg htp.le _)
            (by positivity)).trans hpw
        exact (log_nonpos (div_nonneg (mul_nonneg (hP 0).le (pow_nonneg (abs_nonneg t) p))
          (hP p).le) hle1).trans
          ((by simp [f, (hP 0).ne'] : 0 ≤ f 0 t).trans (le_sup' (fun q ↦ f q t) h0m))
  exact (hc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio R, isOpen_Iio, show t₀ < R by linarith, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)
/-- Coercive growth $\lim_{t \to +\infty} \omega_m(t) = +\infty$ for 1D weight sequences. -/
theorem assocFun1D_tendsto_atTop {m : ℕ → ℝ} (hm : IsWeightSeq1D m) :
    Tendsto (assocFun1D m) atTop atTop := by
  have hP := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm).1; rw [tendsto_atTop]; intro B
  filter_upwards [eventually_ge_atTop (max 1 (exp B * (m 1 / m 0)))] with t ht
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : exp B * m 1 ≤ t * m 0 := (div_le_iff₀ (hP 0)).mp
    (by simpa [mul_div_assoc] using le_trans (le_max_right _ _) ht)
  exact ((log_exp B).symm.trans_le (log_le_log (exp_pos B) (by
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one h1), pow_one, le_div_iff₀ (hP 1)]; linarith))
    ).trans (le_assocFun1D hm (by linarith) 1)
/-- 1D scaling invariance: $\omega_{m^c}(t) = \omega_m(c^{-1} t)$ for $c > 0$. -/
theorem assocFun1D_scaleSeq1D (m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    assocFun1D (scaleSeq1D m c) t = assocFun1D m (c⁻¹ * t) := by
  rw [assocFun1D_def, isotropicLift_scaleSeq1D, assocFun_scaleSeq _ hc]; rfl

/-! ### Quotient Counting Function, Integral Representation, and Komatsu Lemma 4.1 -/

/-- Quotient counting function $\Sigma_m(t) := |\{p \ge 1 : \mu_p \le t\}|$
(`\eqref{counting}`). -/
noncomputable def countingFun (m : ℕ → ℝ) (t : ℝ) : ℕ :=
  Nat.card {p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t}
theorem countingFun_def (m : ℕ → ℝ) (t : ℝ) :
    countingFun m t = Nat.card {p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t} := by rfl
section Counting1D
variable {m : ℕ → ℝ} (hlc : IsLogConvex1D m) (hw : IsWeightSeq1D m)
include hlc hw
/-- Divergence $\lim_{p \to \infty} \mu_p = +\infty$ for 1D log-convex weight sequences. -/
theorem tendsto_stepQuot_atTop : Tendsto (stepQuot m) atTop atTop := by
  have hm := (isWeightSeq1D_iff.mp hw).1; have hP := isPosSeq1D_iff.mp hm
  have htop : Tendsto (fun p : ℕ ↦ (m p / m 0) ^ ((p : ℝ)⁻¹)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((isWeightSeq1D_iff.mp hw).2.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 1, (tendsto_const_inv_pow (hP 0)).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))] with p _ hp2
    rw [div_rpow (hP p).le (hP 0).le]
    exact (div_le_div_of_nonneg_left (rpow_nonneg (hP p).le _) (rpow_pos_of_pos (hP 0) _)
      hp2).trans_eq' (by ring)
  refine tendsto_atTop_mono' atTop ?_ htop; filter_upwards [eventually_ge_atTop 1] with p hp
  have hprod : m p / m 0 ≤ (stepQuot m p) ^ p := by
    rw [div_zero_eq_prod_stepQuot hm p]
    exact (prod_le_prod₀ (fun i _ ↦ (stepQuot_pos hm i).le) fun i hi ↦
      (isLogConvex1D_iff_monotoneOn_stepQuot.mp hlc).2 (Finset.mem_Icc.mp hi).1 hp
        (Finset.mem_Icc.mp hi).2).trans_eq (by simp [prod_const, Nat.card_Icc])
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [← rpow_natCast, ← rpow_mul (stepQuot_pos hm p).le, mul_inv_cancel₀ hp0] using
    rpow_le_rpow (div_nonneg (hP p).le (hP 0).le) hprod (inv_nonneg.mpr (Nat.cast_nonneg p))
/-- Finiteness of `{p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t}` for log-convex weight sequences. -/
theorem finite_setOf_stepQuot_le (t : ℝ) : {p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t}.Finite := by
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp (tendsto_stepQuot_atTop hlc hw) (t + 1)
  exact (finite_Iio K).subset fun p hp ↦ by by_contra h; linarith [hK p (not_lt.mp h), hp.2]
/-- Characterization of `countingFun m t`: for $p \ge 1$, $p \le \Sigma_m(t) \iff \mu_p \le t$. -/
theorem le_countingFun_iff (t : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    p ≤ countingFun m t ↔ stepQuot m p ≤ t := by
  let S : Set ℕ := {q : ℕ | 1 ≤ q ∧ stepQuot m q ≤ t}
  have hSf := finite_setOf_stepQuot_le hlc hw t
  have hS : S = Set.Icc 1 (countingFun m t) := by
    by_cases hne : S.Nonempty
    · have hfn : hSf.toFinset.Nonempty := hne.elim fun x hx ↦ ⟨x, hSf.mem_toFinset.mpr hx⟩
      let q := hSf.toFinset.max' hfn; have hqS : q ∈ S := hSf.mem_toFinset.mp (max'_mem _ hfn)
      have hI : S = Set.Icc 1 q := Set.ext fun i ↦
        ⟨fun hi ↦ ⟨hi.1, le_max' _ i (hSf.mem_toFinset.mpr hi)⟩, fun hi ↦
          ⟨hi.1, ((isLogConvex1D_iff_monotoneOn_stepQuot.mp hlc).2 hi.1 hqS.1 hi.2).trans hqS.2⟩⟩
      have hc : countingFun m t = q := by
        rw [countingFun_def, show {p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t} = S from rfl, hI,
          ← coe_Icc, Nat.card_coe_set_eq, ncard_coe_finset, Nat.card_Icc]; omega
      rw [hc, hI]
    · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, show countingFun m t = 0 by
        rw [countingFun_def, show {p : ℕ | 1 ≤ p ∧ stepQuot m p ≤ t} = S from rfl, hne]; simp]
      ext i; simp
  simpa [S, hp] using (show p ∈ S ↔ p ∈ Set.Icc 1 (countingFun m t) by rw [hS]).symm
/-- Monotonicity of `countingFun m`. -/
theorem countingFun_mono : Monotone (countingFun m) := fun a b hab ↦ by
  by_cases h0 : countingFun m a = 0; · simp [h0]
  have hp := Nat.pos_of_ne_zero h0; exact (le_countingFun_iff hlc hw b hp).mpr
    (((le_countingFun_iff hlc hw a hp).mp le_rfl).trans hab)
/-- When $t < \mu_1$, `countingFun m t = 0`. -/
theorem countingFun_eq_zero_of_lt {t : ℝ} (ht : t < stepQuot m 1) : countingFun m t = 0 := by
  by_contra hne; linarith [(le_countingFun_iff hlc hw t le_rfl).mp (Nat.pos_of_ne_zero hne)]
/-- Finite sum formula $\omega_m(t) = \sum_{1 \le p \le \Sigma_m(t)} \log(t / \mu_p)$, $t > 0$. -/
theorem assocFun1D_eq_sum_countingFun {t : ℝ} (ht : 0 < t) :
    assocFun1D m t = ∑ p ∈ Finset.Icc 1 (countingFun m t), log (t / stepQuot m p) := by
  have hm := (isWeightSeq1D_iff.mp hw).1; let N := countingFun m t
  have hlog : ∀ n : ℕ, log (m 0 * |t| ^ n / m n) = ∑ i ∈ Finset.Icc 1 n, log (t / stepQuot m i) :=
    fun n ↦ by
      rw [show m 0 * |t| ^ n / m n = ∏ i ∈ Finset.Icc 1 n, (t / stepQuot m i) by
        rw [prod_div_distrib, prod_const, Nat.card_Icc, ← div_zero_eq_prod_stepQuot hm n,
          abs_of_pos ht, Nat.add_sub_cancel]
        field_simp [(isPosSeq1D_iff.mp hm 0).ne', (isPosSeq1D_iff.mp hm n).ne'],
        log_prod fun i _ ↦ (div_pos ht (stepQuot_pos hm i)).ne']
  have hle : ∀ n, log (m 0 * |t| ^ n / m n) ≤ ∑ p ∈ Finset.Icc 1 N, log (t / stepQuot m p) :=
    fun n ↦ by
      rw [hlog n]; by_cases hnN : n ≤ N
      · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hnN) fun i hi _ ↦
          log_nonneg ((one_le_div (stepQuot_pos hm i)).mpr
            ((le_countingFun_iff hlc hw t (Finset.mem_Icc.mp hi).1).mp (Finset.mem_Icc.mp hi).2))
      · rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n by ext i; simp; omega,
          sum_union (disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
        have ht0 : ∑ i ∈ Finset.Icc (N + 1) n, log (t / stepQuot m i) ≤ 0 :=
          sum_nonpos fun i hi ↦ log_nonpos (div_nonneg ht.le (stepQuot_pos hm i).le)
            ((div_le_one (stepQuot_pos hm i)).mpr (le_of_lt (by
              by_contra h; push Not at h; have h1 := (Finset.mem_Icc.mp hi).1
              have := (le_countingFun_iff hlc hw t (by omega)).mpr h; omega)))
        linarith
  rw [assocFun1D_eq_sSup hw ht.ne']
  refine le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hle n)) ?_
  rw [← hlog N]; exact le_csSup ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩ ⟨N, rfl⟩
private lemma countingFun_div_int {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ (countingFun m u : ℝ) / u) volume 0 t ∧
      assocFun1D m t = ∫ u in (0 : ℝ)..t, (countingFun m u : ℝ) / u := by
  rcases eq_or_lt_of_le ht with rfl | htp; · simp [assocFun1D_zero, IntervalIntegrable.refl]
  have hm := (isWeightSeq1D_iff.mp hw).1; let N := countingFun m t
  let f : ℕ → ℝ → ℝ := fun p u ↦ if stepQuot m p ≤ u then u⁻¹ else 0
  have hf : ∀ p ∈ Finset.Icc 1 N, IntervalIntegrable (f p) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, f p u = log (t / stepQuot m p) := fun p hp ↦ by
    have ha := stepQuot_pos hm p
    have hat := (le_countingFun_iff hlc hw t (Finset.mem_Icc.mp hp).1).mp (Finset.mem_Icc.mp hp).2
    have h1 : IntervalIntegrable (f p) volume 0 (stepQuot m p) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun u hu ↦ by
        rw [uIoo_of_le ha.le] at hu; simp [f, not_le.mpr hu.2]
    have h2 : IntervalIntegrable (f p) volume (stepQuot m p) t := ((continuousOn_id.inv₀
      fun u (hu : u ∈ Set.Icc (stepQuot m p) t) ↦ (lt_of_lt_of_le ha hu.1).ne'
      ).intervalIntegrable_of_Icc hat).congr_uIoo fun u hu ↦ by
        rw [uIoo_of_le hat] at hu; simp [f, hu.1.le]
    refine ⟨h1.trans h2, ?_⟩
    rw [← integral_add_adjacent_intervals h1 h2, integral_congr_Ioo_of_le ha.le fun u hu ↦
        (by simp [f, not_le.mpr hu.2] : f p u = 0), intervalIntegral.integral_zero, zero_add,
      integral_congr_Ioo_of_le hat fun u hu ↦ (by simp [f, hu.1.le] : f p u = u⁻¹),
      integral_inv_of_pos ha (lt_of_lt_of_le ha hat)]
  have heq : EqOn (fun u : ℝ ↦ (countingFun m u : ℝ) / u)
      (fun u ↦ ∑ p ∈ Finset.Icc 1 N, f p u) (Ioc 0 t) := fun u hu ↦ by
    have hc : countingFun m u = ((Finset.Icc 1 N).filter (fun p ↦ stepQuot m p ≤ u)).card := by
      rw [show (Finset.Icc 1 N).filter (fun p ↦ stepQuot m p ≤ u) = Finset.Icc 1 (countingFun m u)
        by ext p; simp only [mem_filter, Finset.mem_Icc]
           exact ⟨fun ⟨⟨h1, _⟩, hle⟩ ↦ ⟨h1, (le_countingFun_iff hlc hw u h1).mpr hle⟩,
             fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (countingFun_mono hlc hw hu.2)⟩,
               (le_countingFun_iff hlc hw u h1).mp h2⟩⟩, Nat.card_Icc]; omega
    dsimp only; rw [hc, card_filter, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun p _ ↦ by split_ifs with h <;> simp [f, h, div_eq_mul_inv]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le htp.le).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le htp.le).mp
      (IntervalIntegrable.sum (Finset.Icc 1 N) fun p hp ↦ (hf p hp).1)).congr_fun
      (fun u hu ↦ by simpa using (heq hu).symm) measurableSet_Ioc), ?_⟩
  rw [assocFun1D_eq_sum_countingFun hlc hw htp, integral_of_le htp.le,
    setIntegral_congr_fun measurableSet_Ioc heq, ← integral_of_le htp.le,
    integral_finsetSum fun p hp ↦ (hf p hp).1]
  exact sum_congr rfl fun p hp ↦ (hf p hp).2.symm
/-- Integral representation `\eqref{assointrepr}`:
$\omega_m(t) = \int_0^t \frac{\Sigma_m(u)}{u}\,du$ for $t \ge 0$. -/
theorem assocFun1D_eq_integral_countingFun {t : ℝ} (ht : 0 ≤ t) :
    assocFun1D m t = ∫ u in (0 : ℝ)..t, (countingFun m u : ℝ) / u :=
  (countingFun_div_int hlc hw ht).2
/-- Integral representation `\eqref{assointrepr}` starting at $\mu_1$:
$\omega_m(t) = \int_{\mu_1}^t \frac{\Sigma_m(u)}{u}\,du$ for $t \ge 0$. -/
theorem assocFun1D_eq_integral_countingFun_stepQuot {t : ℝ} (ht : 0 ≤ t) :
    assocFun1D m t = ∫ u in (stepQuot m 1)..t, (countingFun m u : ℝ) / u := by
  let μ₁ := stepQuot m 1; have hμ₁ : 0 < μ₁ := stepQuot_pos (isWeightSeq1D_iff.mp hw).1 1
  have hω : assocFun1D m μ₁ = 0 := by
    rw [assocFun1D_eq_sum_countingFun hlc hw hμ₁]; refine sum_eq_zero fun p hp ↦ ?_
    have hp1 := (Finset.mem_Icc.mp hp).1
    have hle := (le_countingFun_iff hlc hw μ₁ hp1).mp (Finset.mem_Icc.mp hp).2
    simp [le_antisymm hle ((isLogConvex1D_iff_monotoneOn_stepQuot.mp hlc).2 (le_refl 1) hp1 hp1),
      hμ₁.ne']
  rcases le_or_gt t μ₁ with htμ | hμt
  · rw [le_antisymm (hω ▸ assocFun1D_monoOn_Ici hw ht hμ₁.le htμ) (assocFun1D_nonneg m t),
      integral_symm, eq_comm, neg_eq_zero, integral_congr_Ioo_of_le htμ fun u hu ↦
        (by rw [countingFun_eq_zero_of_lt hlc hw hu.2]; simp : (countingFun m u : ℝ) / u = 0),
      intervalIntegral.integral_zero]
  · have h_all := countingFun_div_int hlc hw ht
    have hmem : μ₁ ∈ uIcc 0 t := uIcc_of_le ht ▸ ⟨hμ₁.le, hμt.le⟩
    rw [h_all.2, ← integral_add_adjacent_intervals (h_all.1.mono_set (uIcc_subset_uIcc_left hmem))
      (h_all.1.mono_set (uIcc_subset_uIcc_right hmem)),
      ← (countingFun_div_int hlc hw hμ₁.le).2, hω, zero_add]
end Counting1D

private lemma integral_log_div_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ log (t / a) / t ^ 2) (Ioi a) ∧
      ∫ t in Ioi a, log (t / a) / t ^ 2 = a⁻¹ := by
  let G : ℝ → ℝ := fun t ↦ -(log (t / a) + 1) / t
  have hd : ∀ t ∈ Ici a, HasDerivAt G (log (t / a) / t ^ 2) t := fun t ht ↦ by
    have ht0 := lt_of_lt_of_le ha ht
    have hl := (((hasDerivAt_id' t).div_const a).log (div_pos ht0 ha).ne').congr_deriv
      (by field_simp [ht0.ne', ha.ne'] : _ = t⁻¹)
    exact (((hl.add_const 1).neg).div (hasDerivAt_id' t) ht0.ne').congr_deriv
      (by simp only [Pi.neg_apply]; field_simp [ht0.ne']; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    refine Tendsto.congr' (f₁ := fun t : ℝ ↦ -(log t / t) + (log a - 1) * t⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [G]; rw [log_div ht.ne' ha.ne']; field_simp [ht.ne']; ring
    · simpa [mul_zero] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.neg.add
        ((tendsto_const_nhds (x := log a - 1)).mul tendsto_inv_atTop_zero)
  have hnn : ∀ t ∈ Ioi a, 0 ≤ log (t / a) / t ^ 2 := fun t ht ↦
    div_nonneg (log_nonneg ((one_le_div ha).mpr ht.le)) (sq_nonneg t)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htend]; simp [G, ha.ne', neg_div]⟩
private lemma lintegral_log_div_sq {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi 1, ENNReal.ofReal (max 0 (log (t / a)) / t ^ 2) < ⊤) ∧
      (1 < a → ∫⁻ t in Ioi 1, ENNReal.ofReal (max 0 (log (t / a)) / t ^ 2) =
        ENNReal.ofReal a⁻¹) := by
  refine ⟨?_, fun ha1 ↦ ?_⟩
  · have hbd : IntegrableOn (fun t : ℝ ↦ log t / t ^ 2 + |log a| * t ^ (-2 : ℝ)) (Ioi 1) :=
      ((integral_log_div_sq zero_lt_one).1.congr_fun (fun t _ ↦ by rw [div_one])
        measurableSet_Ioi).add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _)
    have hfi : IntegrableOn (fun t : ℝ ↦ max 0 (log (t / a)) / t ^ 2) (Ioi 1) := by
      refine hbd.mono' (((measurable_const.max ((measurable_id.div_const a).log)).div
        (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := lt_trans zero_lt_one ht
      rw [norm_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg t))]
      have hm : max 0 (log (t / a)) ≤ log t + |log a| := by
        rw [log_div ht0.ne' ha.ne']; exact max_le
          (add_nonneg (log_nonneg ht.le) (abs_nonneg _)) (by linarith [neg_abs_le (log a)])
      exact (div_le_div_of_nonneg_right hm (sq_nonneg t)).trans_eq (by
        rw [add_div, div_eq_mul_inv (|log a|), rpow_neg ht0.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast])
    rw [← hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
      div_nonneg (le_max_left _ _) (sq_nonneg t))]; exact hfi.hasFiniteIntegral
  · have hi := integral_log_div_sq ha
    have heq : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (max 0 (log (t / a)) / t ^ 2) =
        (Ioi a).indicator (fun x ↦ ENNReal.ofReal (log (x / a) / x ^ 2)) t := fun t ht ↦ by
      by_cases hta : a < t
      · simp [hta, max_eq_right (log_nonneg ((one_le_div ha).mpr hta.le))]
      · push Not at hta; simp [not_lt.mpr hta, max_eq_left
          (log_nonpos (div_pos (lt_trans zero_lt_one ht) ha).le ((div_le_one ha).mpr hta))]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ha1.le,
      ← ofReal_integral_eq_lintegral_ofReal hi.1 ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ div_nonneg (log_nonneg ((one_le_div ha).mpr ht.le)) (sq_nonneg t)), hi.2]
/-- **Komatsu Lemma 4.1**: For a 1D log-convex weight sequence $m$, $m$ is non-quasianalytic iff
its associated function $\omega_m$ satisfies $(\omega_{\mathrm{nq}})$. -/
theorem isNonQuasianalytic1D_iff_hasOmegaNQ {m : ℕ → ℝ} (hlc : IsLogConvex1D m)
    (hw : IsWeightSeq1D m) : IsNonQuasianalytic1D m ↔ HasOmegaNQ (assocFun1D m) := by
  have hm := (isWeightSeq1D_iff.mp hw).1
  let g : ℕ → ℝ → ℝ≥0∞ := fun p t ↦ ENNReal.ofReal (max 0 (log (t / stepQuot m (p + 1))) / t ^ 2)
  have hsum : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (assocFun1D m t / t ^ 2) = ∑' p : ℕ, g p t :=
    fun t ht ↦ by
      have ht0 := lt_trans zero_lt_one ht; let N := countingFun m t
      have hI : Finset.Icc 1 N = (range N).image (· + 1) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun h ↦ ⟨p - 1, by omega, by omega⟩, fun ⟨a, _, _⟩ ↦ by omega⟩
      have hfin : assocFun1D m t / t ^ 2 =
          ∑ p ∈ range N, max 0 (log (t / stepQuot m (p + 1))) / t ^ 2 := by
        rw [assocFun1D_eq_sum_countingFun hlc hw ht0, hI, sum_image (by simp), sum_div]
        exact sum_congr rfl fun q hq ↦ by
          rw [max_eq_right (log_nonneg ((one_le_div (stepQuot_pos hm _)).mpr
            ((le_countingFun_iff hlc hw t (Nat.succ_pos q)).mp
              (Nat.succ_le_of_lt (Finset.mem_range.mp hq)))))]
      rw [hfin, tsum_eq_sum (s := range N) fun p hp ↦ by
        have hlt : t < stepQuot m (p + 1) := by
          by_contra hle; push Not at hle
          have := (le_countingFun_iff hlc hw t (Nat.succ_pos p)).mpr hle
          have := Finset.mem_range.not.mp hp; omega
        dsimp only [g]; rw [max_eq_left (log_nonpos (div_pos ht0 (stepQuot_pos hm _)).le
          ((div_le_one (stepQuot_pos hm _)).mpr hlt.le)), zero_div, ENNReal.ofReal_zero],
        ENNReal.ofReal_sum_of_nonneg fun p _ ↦ div_nonneg (le_max_left _ _) (sq_nonneg t)]
  have hlint : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (assocFun1D m t / t ^ 2) =
      ∑' p : ℕ, ∫⁻ t in Ioi 1, g p t := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hsum]
    exact lintegral_tsum fun p ↦ (ENNReal.measurable_ofReal.comp
      ((measurable_const.max ((measurable_id.div_const (stepQuot m (p + 1))).log)).div
        (measurable_id.pow_const 2))).aemeasurable
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ assocFun1D m t / t ^ 2)
      (volume.restrict (Ioi 1)) :=
    (((assocFun1D_continuousOn_Ici hw).mono fun _ ht ↦ (lt_trans zero_lt_one ht).le).div
      (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2
      (lt_trans zero_lt_one ht).ne').aestronglyMeasurable measurableSet_Ioi
  let K := countingFun m 1
  have htail : ∀ p : ℕ, ∫⁻ t in Ioi 1, g (p + K) t = ENNReal.ofReal (stepQuot m (p + K + 1))⁻¹ :=
    fun p ↦ (lintegral_log_div_sq (stepQuot_pos hm _)).2 (by
      by_contra hle; push Not at hle
      have := (le_countingFun_iff hlc hw 1 (Nat.succ_pos (p + K))).mpr hle; omega)
  have hti : (∑' p : ℕ, ENNReal.ofReal (stepQuot m (p + K + 1))⁻¹) < ⊤ ↔
      Summable (fun p : ℕ ↦ (stepQuot m (p + K + 1))⁻¹) :=
    ⟨fun hlt ↦ summable_of_sum_le
      (c := (∑' p : ℕ, ENNReal.ofReal (stepQuot m (p + K + 1))⁻¹).toReal)
      (fun p ↦ inv_nonneg.mpr (stepQuot_pos hm _).le) fun s ↦
        (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp (by
          rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ inv_nonneg.mpr (stepQuot_pos hm _).le]
          exact sum_le_tsum s), Summable.tsum_ofReal_lt_top⟩
  rw [hasOmegaNQ_iff, IntegrableOn, Integrable, and_iff_right hmeas,
    hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
      div_nonneg (assocFun1D_nonneg m t) (sq_nonneg t)), hlint, ← (CompleteLattice.summable
      (f := fun p ↦ ∫⁻ t in Ioi 1, g (p + K) t)).sum_add_tsum_nat_add',
    ENNReal.add_lt_top, and_iff_right (ENNReal.sum_lt_top.mpr fun p _ ↦
      (lintegral_log_div_sq (stepQuot_pos hm (p + 1))).1)]
  simp_rw [htail]; rw [hti, summable_nat_add_iff K (f := fun p ↦ (stepQuot m (p + 1))⁻¹),
    isNonQuasianalytic1D_iff]

end Papers.arxiv_2607_28112
