module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26276.Geometry
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Submanifold.Graph

/-!
# Tangency Manifold, Discrete Common Tangencies, Angular Windows, and Singular Side

Formalizes the real-analytic submanifold structure of $\mathcal{T}_p$, nonemptiness and infinity
of $\mathcal{T}_p$, $|\mathcal{T}_p \cap \mathcal{T}_q| = 8$ for $p \ne q$, finiteness of
non-simple tangencies (`lm:discrete_tangency`), the isolated angular window (`lm:window`), and
the singular side characterization (`lm:side`) from Section 2 of `arXiv:2610.26276` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.isMAnalyticSubmanifold_tangencySet`
- `Papers.arxiv_2610_26276.RodGeometry.ncard_tangencySet_inter_eq_eight`
- `Papers.arxiv_2610_26276.RodGeometry.finite_tangencySet_diff_simpleTangencySet`
- `Papers.arxiv_2610_26276.RodGeometry.angularWindow`
- `Papers.arxiv_2610_26276.RodGeometry.gFunReal_neg_iff_singSide`

## Source correspondence

- `Article.tex:335-386`: `isMAnalyticSubmanifold_tangencySet`,
  `existsUnique_tangency_of_singSide_omega`.
- `Article.tex:418-435`: `ncard_tangencySet_inter_eq_eight`,
  `finite_tangencySet_diff_simpleTangencySet`, `isOpen_simpleTangencySet_in_tangencySet`.
- `Article.tex:450-480`: `angularWindow`,
  `gFunReal_neg_iff_singSide`, `boundaryLine_disjoint_rodClosedBall_of_singSide`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_26276
open Filter InnerProductSpace MeasureTheory Real Topology
open scoped Manifold

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma inner_two' (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma addCircle_coe_eq_coe_of_abs_sub_lt {x y : ℝ} (h : |x - y| < 2 * Real.pi)
    (heq : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) : x = y := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq; obtain ⟨k, hk⟩ := heq
  rw [zsmul_eq_mul] at hk; by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul] at hk; linarith
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have habs : |(k : ℝ)| * (2 * Real.pi) = |x - y| := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, hk, ← abs_neg]; ring_nf
    nlinarith [Real.two_pi_pos]
private lemma addCircle_injOn_Ioo (ω₀ : ℝ) : Set.InjOn
    (fun ω : ℝ ↦ (ω : AddCircle (2 * Real.pi))) (Set.Ioo (ω₀ - Real.pi) (ω₀ + Real.pi)) :=
  fun _ h₁ _ h₂ heq ↦ addCircle_coe_eq_coe_of_abs_sub_lt
    (abs_lt.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) heq

/-- Every unit vector $u \in \mathbb{R}^2$ equals $\theta(\alpha)$ for some $\alpha$. -/
theorem exists_dirVec_eq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, dirVec α = u := by
  have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hu
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp
    ((sq_le_one_iff_abs_le_one (u.ofLp 0)).mp (by nlinarith [sq_nonneg (u.ofLp 1)]))
  let α₀ := Real.arccos (u.ofLp 0); have hcos := Real.cos_arccos ha_lo ha_hi
  have hsin_sq : Real.sin α₀ ^ 2 = u.ofLp 1 ^ 2 := by
    have := Real.cos_sq_add_sin_sq α₀; dsimp [α₀] at this ⊢; rw [hcos] at this; linarith
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg (u.ofLp 0)) (Real.arccos_le_pi (u.ofLp 0))
  refine ⟨if 0 ≤ u.ofLp 1 then α₀ else -α₀, ?_⟩; ext i; fin_cases i <;> split_ifs with hb
  · simpa [α₀] using hcos
  · simpa [α₀, Real.cos_neg] using hcos
  · simpa using (sq_eq_sq₀ hsin_nn hb).mp hsin_sq
  · push Not at hb
    have hs : Real.sin α₀ = -u.ofLp 1 := (sq_eq_sq₀ hsin_nn (by linarith)).mp (by linarith)
    simpa [Real.sin_neg] using congrArg Neg.neg hs
/-- Every $v \in \mathbb{R}^2$ writes as $\|v\| \theta(\alpha)$ for some $\alpha$. -/
theorem exists_eq_norm_smul_dirVec (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ, v = ‖v‖ • dirVec α := by
  by_cases hv : v = 0
  · subst hv; exact ⟨0, by simp⟩
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨α, hα⟩ := exists_dirVec_eq_of_norm_eq_one (u := ‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
    exact ⟨α, by rw [hα, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
/-- Injectivity of `circleDir` on $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem circleDir_injective : Function.Injective circleDir := by
  intro a b hab
  obtain ⟨α, rfl⟩ := Quotient.exists_rep a; obtain ⟨β, rfl⟩ := Quotient.exists_rep b
  simp only [circleDir_coe] at hab
  have hcos : Real.cos α = Real.cos β := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hab
  have hsin : Real.sin α = Real.sin β := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hab
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (α - β)).mp (by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq β)
  exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
    ⟨-k, by rw [neg_smul, zsmul_eq_mul, hk]; ring⟩)
private lemma sin_eq_sin_addCircle_iff (x y : ℝ) : Real.sin x = Real.sin y ↔
    (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) ∨
      (x : AddCircle (2 * Real.pi)) = ((Real.pi - y : ℝ) : AddCircle (2 * Real.pi)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : 2 * Real.sin ((x - y) / 2) * Real.cos ((x + y) / 2) = 0 := by
      have := Real.sin_sub_sin x y; linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
      exact Or.inl (QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨-k, by rw [neg_smul, zsmul_eq_mul]; linarith⟩))
    · rw [← Real.sin_pi_div_two_sub] at h2; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h2
      exact Or.inr (QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨k, by rw [zsmul_eq_mul]; linarith⟩))
  · rintro (h | h) <;> rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h <;>
      obtain ⟨k, hk⟩ := h <;> rw [zsmul_eq_mul] at hk
    · rw [show y = x + k * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi]
    · rw [show x = Real.pi - y - k * (2 * Real.pi) by linarith, Real.sin_sub_int_mul_two_pi,
        Real.sin_pi_sub]
private lemma coe_arcsin_ne_pi_sub_arcsin {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    ((Real.arcsin c : ℝ) : AddCircle (2 * Real.pi)) ≠
      ((Real.pi - Real.arcsin c : ℝ) : AddCircle (2 * Real.pi)) := fun heq ↦ by
  have ha1 : -(Real.pi / 2) < Real.arcsin c := by
    rw [← Real.arcsin_neg_one]; exact Real.arcsin_lt_arcsin le_rfl hc.1 (by linarith [hc.2])
  have ha2 := Real.arcsin_lt_pi_div_two.mpr hc.2
  linarith [addCircle_coe_eq_coe_of_abs_sub_lt (abs_lt.mpr ⟨by linarith, by linarith⟩ :
    |Real.arcsin c - (Real.pi - Real.arcsin c)| < 2 * Real.pi) heq]
private lemma sin_sub_eq_iff_addCircle (α ω c : ℝ) (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sin (α - ω) = c ↔
      (ω : AddCircle (2 * Real.pi)) = ((α - Real.arcsin c : ℝ) : AddCircle (2 * Real.pi)) ∨
      (ω : AddCircle (2 * Real.pi)) =
        ((α - (Real.pi - Real.arcsin c) : ℝ) : AddCircle (2 * Real.pi)) := by
  conv_lhs => rw [← Real.sin_arcsin hc.1.le hc.2.le, sin_eq_sin_addCircle_iff]
  have key (a b x : AddCircle (2 * Real.pi)) : a - x = b ↔ x = a - b :=
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
  simp only [AddCircle.coe_sub, key]
private noncomputable def eSwap : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.2, v.1]
  invFun u := (u 1, u 0)
  left_inv _ := rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := (continuous_apply 1).prodMk (continuous_apply 0)
@[simp] private lemma eSwap_apply_zero (v : ℝ × ℝ) : eSwap v 0 = v.2 := rfl
@[simp] private lemma eSwap_apply_one (v : ℝ × ℝ) : eSwap v 1 = v.1 := rfl
@[simp] private lemma eSwap_symm_apply (u : Fin 2 → ℝ) : eSwap.symm u = (u 1, u 0) := rfl
namespace RodGeometry
/-- Joint real analyticity of $(\psi,\omega) \mapsto n_p(\psi,\omega)$ on $\mathbb{R}^2$. -/
theorem analyticAt_nProjReal (G : RodGeometry) (p : Fin G.K) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ ↦ G.nProjReal p w.1 w.2) z := by
  let c := G.centers p
  rw [show (fun w : ℝ × ℝ ↦ G.nProjReal p w.1 w.2) = fun w : ℝ × ℝ ↦
    (-Real.sin w.2) * (c.ofLp 0 - G.rOut * Real.cos w.1) +
      Real.cos w.2 * (c.ofLp 1 - G.rOut * Real.sin w.1) by
    ext w; rw [G.nProjReal_apply, inner_two', perpVec_ofLp_zero, perpVec_ofLp_one, PiLp.sub_apply,
      PiLp.sub_apply, G.outerPt_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, dirVec_ofLp_zero, dirVec_ofLp_one]]
  exact (((Real.analyticAt_sin.comp analyticAt_snd).fun_neg).mul
    (analyticAt_const.sub (analyticAt_const.mul (Real.analyticAt_cos.comp analyticAt_fst)))).add
    ((Real.analyticAt_cos.comp analyticAt_snd).mul
      (analyticAt_const.sub (analyticAt_const.mul (Real.analyticAt_sin.comp analyticAt_fst))))
/-- Joint real analyticity of $(\psi,\omega) \mapsto G_p(\psi,\omega)$ on $\mathbb{R}^2$. -/
theorem analyticAt_gFunReal (G : RodGeometry) (p : Fin G.K) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ ↦ G.gFunReal p w.1 w.2) z := by
  rw [show (fun w : ℝ × ℝ ↦ G.gFunReal p w.1 w.2) =
    fun w : ℝ × ℝ ↦ G.nProjReal p w.1 w.2 ^ 2 - G.r ^ 2 from
      funext fun w ↦ G.gFunReal_apply p w.1 w.2]
  exact ((G.analyticAt_nProjReal p z).pow 2).sub analyticAt_const
/-- Joint continuity of $(\psi,\omega) \mapsto t_p(\psi,\omega)$ on $\mathbb{R}^2$. -/
theorem continuous_tProjReal (G : RodGeometry) (p : Fin G.K) :
    Continuous (fun w : ℝ × ℝ ↦ G.tProjReal p w.1 w.2) := by
  let c := G.centers p
  rw [show (fun w : ℝ × ℝ ↦ G.tProjReal p w.1 w.2) = fun w : ℝ × ℝ ↦
    Real.cos w.2 * (c.ofLp 0 - G.rOut * Real.cos w.1) +
      Real.sin w.2 * (c.ofLp 1 - G.rOut * Real.sin w.1) by
    ext w; rw [G.tProjReal_apply, inner_two', dirVec_ofLp_zero, dirVec_ofLp_one, PiLp.sub_apply,
      PiLp.sub_apply, G.outerPt_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, dirVec_ofLp_zero, dirVec_ofLp_one]]
  fun_prop
/-- Injectivity of `circleOuterPt` on $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem circleOuterPt_injective (G : RodGeometry) : Function.Injective G.circleOuterPt := by
  intro a b hab
  obtain ⟨α, rfl⟩ := Quotient.exists_rep a; obtain ⟨β, rfl⟩ := Quotient.exists_rep b
  simp only [circleOuterPt_coe, outerPt_apply] at hab
  exact circleDir_injective
    (by simpa [circleDir_coe] using smul_right_injective _ G.rOut_pos.ne' hab)
/-- Existence and uniqueness of $\psi \in \mathbb{R}/2\pi\mathbb{Z}$ for a given rod $p$,
singular side $s \in \{+1, -1\}$, and direction $\omega \in \mathbb{R}/2\pi\mathbb{Z}$. -/
theorem existsUnique_tangency_of_singSide_omega (G : RodGeometry) (p : Fin G.K)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (ω : AddCircle (2 * Real.pi)) :
    ∃! ψ : AddCircle (2 * Real.pi),
      (ψ, ω) ∈ G.tangencySet p ∧ G.circleSingSide p ψ ω = s := by
  obtain ⟨ωr, rfl⟩ := Quotient.exists_rep ω
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let y : EuclideanSpace ℝ (Fin 2) := G.centers p - (s * G.r) • perpVec ωr
  have hy_norm : ‖y‖ < G.rOut := by
    have hyc : ‖y - G.centers p‖ = G.r := by
      rw [show y - G.centers p = -(s * G.r) • perpVec ωr by dsimp [y]; module, norm_smul,
        norm_perpVec, mul_one, Real.norm_eq_abs, abs_neg, abs_mul, hs_abs, one_mul,
        abs_of_pos G.r_pos]
    have htri := norm_add_le (y - G.centers p) (G.centers p)
    rw [sub_add_cancel, hyc] at htri; linarith [G.centers_in_ball p]
  let a : ℝ := ⟪y, dirVec ωr⟫_ℝ; let disc : ℝ := a ^ 2 + G.rOut ^ 2 - ‖y‖ ^ 2
  have hgap := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) G.rOut_pos.le).mpr hy_norm)
  have hdisc_pos : 0 < disc := by dsimp [disc]; nlinarith [sq_nonneg a]
  have hsqrt_gt : |a| < Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by dsimp [disc]; linarith)
  let t₀ : ℝ := a + Real.sqrt disc; let x : EuclideanSpace ℝ (Fin 2) := y - t₀ • dirVec ωr
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [neg_abs_le a, hsqrt_gt]
  have hx_norm : ‖x‖ = G.rOut := (sq_eq_sq₀ (norm_nonneg _) G.rOut_pos.le).mp (by
    dsimp [x]; rw [norm_sub_sq_real, norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    have hsqrt2 := Real.sq_sqrt hdisc_pos.le; dsimp [t₀, a, disc] at hsqrt2 ⊢
    linear_combination hsqrt2)
  obtain ⟨ψr, hψr⟩ := exists_dirVec_eq_of_norm_eq_one (u := G.rOut⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr G.rOut_pos), hx_norm,
      inv_mul_cancel₀ G.rOut_pos.ne'])
  have hx_eq : G.outerPt ψr = x := by
    rw [G.outerPt_apply, hψr, smul_smul, mul_inv_cancel₀ G.rOut_pos.ne', one_smul]
  have hdiff : G.centers p - G.outerPt ψr = t₀ • dirVec ωr + (s * G.r) • perpVec ωr := by
    rw [hx_eq]; dsimp [x, y]; module
  have ht_eq : G.tProjReal p ψr ωr = t₀ := by
    rw [G.tProjReal_apply, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_dirVec, one_pow, mul_one, inner_dirVec_perpVec, mul_zero,
      add_zero]
  have hn_eq : G.nProjReal p ψr ωr = s * G.r := by
    rw [G.nProjReal_apply, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
      inner_perpVec_dirVec, mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_perpVec,
      one_pow, mul_one]
  have hside_eq : G.singSide p ψr ωr = s := by
    rw [G.singSide_apply, hn_eq]; rcases hs with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [G.r_pos]) h
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [G.r_pos])
  refine ⟨(ψr : AddCircle (2 * Real.pi)), ⟨?_, by rw [G.circleSingSide_coe]; exact hside_eq⟩, ?_⟩
  · rw [G.coe_mem_tangencySet_iff, hn_eq, ht_eq, abs_mul, hs_abs, one_mul, abs_of_pos G.r_pos]
    exact ⟨rfl, ht₀_pos⟩
  · intro ψ' ⟨hmem', hside'⟩; obtain ⟨ψr', rfl⟩ := Quotient.exists_rep ψ'
    rw [G.coe_mem_tangencySet_iff] at hmem'; rw [G.circleSingSide_coe] at hside'
    let t' := G.tProjReal p ψr' ωr
    have hx'_eq : G.outerPt ψr' = y - t' • dirVec ωr := by
      have hc := G.centers_sub_outerPt_eq p ψr' ωr
      rw [G.nProjReal_eq_singSide_mul_r p hmem'.1, hside'] at hc
      rw [show G.outerPt ψr' = G.centers p - (G.centers p - G.outerPt ψr') by abel, hc]
      dsimp [y, t']; abel
    have hsq' : (t' - a) ^ 2 = Real.sqrt disc ^ 2 := by
      have hno : ‖y - t' • dirVec ωr‖ ^ 2 = G.rOut ^ 2 := by rw [← hx'_eq, G.norm_outerPt]
      rw [norm_sub_sq_real, norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right] at hno
      rw [Real.sq_sqrt hdisc_pos.le]; dsimp [a, disc] at hno ⊢; linarith
    have ht'_eq : t' = t₀ := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq').elim
      (fun _ ↦ by dsimp [t₀]; linarith) fun _ ↦
        absurd hmem'.2 (show t' < 0 by linarith [le_abs_self a, hsqrt_gt]).not_gt
    exact G.circleOuterPt_injective
      (by simpa [G.circleOuterPt_coe] using hx'_eq.trans (by rw [ht'_eq, hx_eq]))
/-- For every angle $\omega \in \mathbb{R}$, there exists $\psi \in \mathbb{R}$ with
$(\psi,\omega) \in \mathcal{T}_p$ and $n_p(\psi,\omega) = r$. -/
theorem exists_tangency_of_omega (G : RodGeometry) (p : Fin G.K) (ω : ℝ) :
    ∃ ψ : ℝ, ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ G.tangencySet p ∧
      G.nProjReal p ψ ω = G.r := by
  obtain ⟨ψc, ⟨hmem, hside⟩, _⟩ :=
    G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl) (ω : AddCircle (2 * Real.pi))
  obtain ⟨ψ, rfl⟩ := Quotient.exists_rep ψc
  have hn := (G.coe_mem_tangencySet_iff p ψ ω).mp hmem; rw [G.circleSingSide_coe] at hside
  exact ⟨ψ, hmem, by rw [G.nProjReal_eq_singSide_mul_r p hn.1, hside, one_mul]⟩
/-- The tangency set $\mathcal{T}_p$ is nonempty. -/
theorem tangencySet_nonempty (G : RodGeometry) (p : Fin G.K) : (G.tangencySet p).Nonempty :=
  let ⟨_, hmem, _⟩ := G.exists_tangency_of_omega p 0; ⟨_, hmem⟩
/-- The tangency set $\mathcal{T}_p$ is infinite. -/
theorem tangencySet_infinite (G : RodGeometry) (p : Fin G.K) : (G.tangencySet p).Infinite := by
  let f : ℝ → AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) := fun ω ↦
    (Classical.choose (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
      (ω : AddCircle (2 * Real.pi))), (ω : AddCircle (2 * Real.pi)))
  have hf_inj : Set.InjOn f (Set.Ioo (-Real.pi) Real.pi) := fun _ h₁ _ h₂ heq ↦
    addCircle_injOn_Ioo 0 (by simpa using h₁) (by simpa using h₂) (congrArg Prod.snd heq)
  refine ((Set.Ioo_infinite (by linarith [Real.pi_pos])).image hf_inj).mono ?_
  intro τ hτ; rcases hτ with ⟨ω, _, rfl⟩
  exact (Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
    (ω : AddCircle (2 * Real.pi)))).1.1
private lemma isMAnalyticSubmanifold_tangencySet_eSwap (G : RodGeometry) (p : Fin G.K) :
    TauCeti.IsMAnalyticSubmanifold (𝓘(ℝ).prod 𝓘(ℝ)) eSwap 1 (G.tangencySet p) := by
  rw [TauCeti.isMAnalyticSubmanifold_iff_exists_isOpen_extChartAt]
  refine ⟨G.tangencySet_nonempty p, fun τ₀ hτ₀ ↦ ?_⟩
  let ext := extChartAt (𝓘(ℝ).prod 𝓘(ℝ)) τ₀; let z₀ := ext τ₀; let ψ₀ := z₀.1; let ω₀ := z₀.2
  have hz₀_tgt : z₀ ∈ ext.target := mem_extChartAt_target τ₀
  have hext_symm (z) (hz : z ∈ ext.target) :
      ext.symm z = ((z.1 : AddCircle (2 * Real.pi)), (z.2 : AddCircle (2 * Real.pi))) := by
    dsimp only [ext] at hz ⊢; rw [extChartAt_prod τ₀] at hz ⊢
    exact Prod.ext (AddCircle.extChartAt_symm_apply τ₀.1 hz.1)
      (AddCircle.extChartAt_symm_apply τ₀.2 hz.2)
  have hτ₀' :
      ((ψ₀ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet p := by
    have hr : ((ψ₀ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) = τ₀ := by
      simpa [z₀, ψ₀, ω₀] using
        (hext_symm z₀ hz₀_tgt).symm.trans (ext.left_inv (mem_extChartAt_source τ₀))
    exact hr.symm ▸ hτ₀
  have hτ₀_mem := (G.coe_mem_tangencySet_iff p ψ₀ ω₀).mp hτ₀'
  have hg₀ : G.gFunReal p ψ₀ ω₀ = 0 := by rw [G.gFunReal_apply, ← sq_abs, hτ₀_mem.1, sub_self]
  have hderiv_ne : deriv (fun ω ↦ G.gFunReal p ψ₀ ω) ω₀ ≠ 0 := by
    rw [(G.hasDerivAt_gFunReal_omega p ψ₀ ω₀).deriv]
    exact abs_pos.mp (G.abs_deriv_gFunReal_pos p hτ₀')
  obtain ⟨φ, hφ_an, hφ₀, hφ_eq⟩ :=
    (G.analyticAt_gFunReal p (ψ₀, ω₀)).exists_analyticAt_eventually_eq_zero_iff hg₀ hderiv_ne
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp (by
    rw [← nhds_prod_eq]
    exact Filter.inter_mem (Filter.inter_mem ((isOpen_extChartAt_target τ₀).mem_nhds hz₀_tgt)
      ((G.continuous_tProjReal p).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hτ₀_mem.2))) hφ_eq.2 :
    ext.target ∩ {w : ℝ × ℝ | 0 < G.tProjReal p w.1 w.2} ∩
      {w : ℝ × ℝ | G.gFunReal p w.1 w.2 = 0 ↔ φ w.1 = w.2} ∈ 𝓝 ψ₀ ×ˢ 𝓝 ω₀)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨δ₀, hδ₀, hball_δ₀⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((isOpen_analyticAt ℝ φ).mem_nhds hφ_an)
    (hφ_an.continuousAt.preimage_mem_nhds (by simpa [hφ₀] using Metric.ball_mem_nhds ω₀ hε₂)))
  let δ := min ε₁ δ₀; have hδ : 0 < δ := lt_min hε₁ hδ₀
  let B₁ := Set.Ioo (ψ₀ - δ) (ψ₀ + δ); let B₂ := Set.Ioo (ω₀ - ε₂) (ω₀ + ε₂)
  have hIoo_ball (x₀ r₁ r₂ : ℝ) (hr : r₁ ≤ r₂) :
      Set.Ioo (x₀ - r₁) (x₀ + r₁) ⊆ Metric.ball x₀ r₂ := fun x hx ↦ Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hB₁_δ₀ := hIoo_ball ψ₀ δ δ₀ (min_le_right ε₁ δ₀)
  have hbox_good : B₁ ×ˢ B₂ ⊆ ext.target ∩ {w : ℝ × ℝ | 0 < G.tProjReal p w.1 w.2} ∩
      {w : ℝ × ℝ | G.gFunReal p w.1 w.2 = 0 ↔ φ w.1 = w.2} :=
    (Set.prod_mono ((hIoo_ball ψ₀ δ ε₁ (min_le_left ε₁ δ₀)).trans hball₁)
      ((hIoo_ball ω₀ ε₂ ε₂ le_rfl).trans hball₂)).trans hU_sub
  let U : Set (Fin 2 → ℝ) := eSwap '' (B₁ ×ˢ B₂)
  have hz₀_B : (ψ₀, ω₀) ∈ B₁ ×ˢ B₂ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let S₁ : Set (Fin 1 → ℝ) := {u : Fin 1 → ℝ | u 0 ∈ B₁}; let f₁ := fun u : Fin 1 → ℝ ↦ φ (u 0)
  have hS₁_sub : TauCeti.IsAnalyticSubmanifold 1 S₁ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).isAnalyticSubmanifold ⟨![ψ₀], hz₀_B.1⟩
  have hf₁_an : AnalyticOnNhd ℝ f₁ S₁ := fun u hu ↦ ((hball_δ₀ (hB₁_δ₀ hu)).1).comp_of_eq
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 1)).analyticAt u) rfl
  have hgraph := hS₁_sub.graph (hf₁_an.analyticOnSubmanifold hS₁_sub)
  have hinter_eq : U ∩ (eSwap ∘ ext) '' (G.tangencySet p ∩ ext.source) =
      {v : Fin 2 → ℝ | Fin.tail v ∈ S₁ ∧ v 0 = f₁ (Fin.tail v)} := by
    ext v; let ψ := v 1; let ω := v 0
    have hv_eq : v = eSwap (ψ, ω) := by ext i; fin_cases i <;> rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hwB, hweq⟩, ⟨τ, ⟨hτ, hτ_src⟩, hτeq⟩⟩
      have hw_eq : w = (ψ, ω) := eSwap.injective (hweq.trans hv_eq); subst hw_eq
      have hw_good := hbox_good hwB
      have hτ_val : τ = ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) := by
        rw [← ext.left_inv hτ_src, eSwap.injective (hτeq.trans hv_eq)]
        exact hext_symm (ψ, ω) hw_good.1.1
      rw [hτ_val] at hτ; exact ⟨hwB.1, (hw_good.2.mp (by
        rw [G.gFunReal_apply, ← sq_abs, ((G.coe_mem_tangencySet_iff p ψ ω).mp hτ).1,
          sub_self])).symm⟩
    · rintro ⟨hvS, hv0⟩
      have hω_ball := Metric.mem_ball.mp ((hball_δ₀ (hB₁_δ₀ hvS)).2)
      rw [Real.dist_eq, abs_lt] at hω_ball
      change -ε₂ < φ ψ - ω₀ ∧ φ ψ - ω₀ < ε₂ at hω_ball
      have hωB : ω ∈ B₂ := by
        change ω = φ ψ at hv0; rw [hv0]; exact ⟨by linarith [hω_ball.1], by linarith [hω_ball.2]⟩
      have hmem_B : (ψ, ω) ∈ B₁ ×ˢ B₂ := ⟨hvS, hωB⟩; have hw_good := hbox_good hmem_B
      let τ := ext.symm (ψ, ω); have hτ_eq := hext_symm (ψ, ω) hw_good.1.1
      have hg_zero : G.gFunReal p ψ ω = 0 := hw_good.2.mpr hv0.symm
      have hn_eq : |G.nProjReal p ψ ω| = G.r := (sq_eq_sq₀ (abs_nonneg _) G.r_pos.le).mp (by
        rw [G.gFunReal_apply, sub_eq_zero] at hg_zero; simpa [sq_abs] using hg_zero)
      refine ⟨⟨(ψ, ω), hmem_B, hv_eq.symm⟩, τ,
        ⟨by
          change ext.symm (ψ, ω) ∈ G.tangencySet p
          rw [hτ_eq, G.coe_mem_tangencySet_iff]; exact ⟨hn_eq, hw_good.1.2⟩,
          ext.map_target hw_good.1.1⟩, ?_⟩
      simp only [Function.comp_apply, τ, ext.right_inv hw_good.1.1, hv_eq]
  dsimp only [ext] at hinter_eq
  refine ⟨U, eSwap.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo), ⟨(ψ₀, ω₀), hz₀_B, rfl⟩,
    Set.image_mono (hbox_good.trans (Set.inter_subset_left.trans Set.inter_subset_left)), ?_⟩
  rw [← hinter_eq] at hgraph; exact hgraph
/-- The tangency set $\mathcal{T}_p$ is a real-analytic $1$-dimensional submanifold of
$(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
theorem isMAnalyticSubmanifold_tangencySet (G : RodGeometry) (p : Fin G.K)
    (e : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
    TauCeti.IsMAnalyticSubmanifold (𝓘(ℝ).prod 𝓘(ℝ)) e 1 (G.tangencySet p) :=
  (G.isMAnalyticSubmanifold_tangencySet_eSwap p).of_continuousLinearEquiv e
private lemma inner_perpVec_dirVec_eq_sin_sub (ω α : ℝ) :
    ⟪perpVec ω, dirVec α⟫_ℝ = Real.sin (α - ω) := by
  rw [inner_two', perpVec_ofLp_zero, perpVec_ofLp_one, dirVec_ofLp_zero, dirVec_ofLp_one,
    Real.sin_sub]; ring
private lemma nProjReal_sub_nProjReal (G : RodGeometry) (p q : Fin G.K) (ψ ω : ℝ) :
    G.nProjReal q ψ ω - G.nProjReal p ψ ω = ⟪perpVec ω, G.centers q - G.centers p⟫_ℝ := by
  rw [G.nProjReal_apply, G.nProjReal_apply, ← inner_sub_right]; congr 1; abel
private noncomputable def boolSign (b : Bool) : ℝ := if b then 1 else -1
private lemma boolSign_mem_or (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]
private lemma decide_nonneg_nProj_eq_iff (G : RodGeometry) (p : Fin G.K)
    (ψ ω : AddCircle (2 * Real.pi)) (b : Bool) :
    decide (0 ≤ G.nProj p ψ ω) = b ↔ G.circleSingSide p ψ ω = boolSign b := by
  rw [G.circleSingSide_def]; dsimp only; split_ifs with h <;> cases b <;> simp [boolSign, h] <;>
    norm_num
/-- Explicit bijection `Bool × Bool × Bool ≃ ↥(G.tangencySet p ∩ G.tangencySet q)` for `p ≠ q`. -/
theorem equiv_inter_tangencySet (G : RodGeometry) {p q : Fin G.K} (hpq : p ≠ q) :
    Nonempty (Bool × Bool × Bool ≃ ↥(G.tangencySet p ∩ G.tangencySet q)) := by
  let d : ℝ := ‖G.centers q - G.centers p‖
  have hd_gt : 2 * G.r < d := by
    dsimp [d]; rw [norm_sub_rev]; exact G.centers_pairwise_disjoint p q hpq
  have hd_pos : 0 < d := by linarith [G.r_pos]
  let α : ℝ := Classical.choose (exists_eq_norm_smul_dirVec (G.centers q - G.centers p))
  have hα : G.centers q - G.centers p = d • dirVec α :=
    Classical.choose_spec (exists_eq_norm_smul_dirVec (G.centers q - G.centers p))
  have hndiff (ψ ω : ℝ) : G.nProjReal q ψ ω - G.nProjReal p ψ ω = d * Real.sin (α - ω) := by
    rw [G.nProjReal_sub_nProjReal p q ψ ω, hα, inner_smul_right, inner_perpVec_dirVec_eq_sin_sub]
  let cOf (s₁ s₂ : Bool) : ℝ := (boolSign s₂ - boolSign s₁) * G.r / d
  have hcOf_mem (s₁ s₂ : Bool) : cOf s₁ s₂ ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hle : |boolSign s₂ - boolSign s₁| ≤ 2 := by
      cases s₁ <;> cases s₂ <;> norm_num [boolSign]
    exact abs_lt.mp (by
      dsimp [cOf]; rw [abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos G.r_pos, div_lt_one hd_pos]
      nlinarith [G.r_pos])
  let uOf (s₁ s₂ : Bool) : ℝ := Real.arcsin (cOf s₁ s₂)
  let ωReal (s₁ s₂ b : Bool) : ℝ := if b then α - uOf s₁ s₂ else α - (Real.pi - uOf s₁ s₂)
  let ωCircle (s₁ s₂ b : Bool) : AddCircle (2 * Real.pi) :=
    (ωReal s₁ s₂ b : AddCircle (2 * Real.pi))
  let ψCircle (s₁ s₂ b : Bool) : AddCircle (2 * Real.pi) :=
    Classical.choose (G.existsUnique_tangency_of_singSide_omega p (boolSign_mem_or s₁)
      (ωCircle s₁ s₂ b))
  have hψ_spec (s₁ s₂ b : Bool) := (Classical.choose_spec
    (G.existsUnique_tangency_of_singSide_omega p (boolSign_mem_or s₁) (ωCircle s₁ s₂ b))).1
  have hq_mem (s₁ s₂ b : Bool) : (ψCircle s₁ s₂ b, ωCircle s₁ s₂ b) ∈ G.tangencySet q ∧
      G.circleSingSide q (ψCircle s₁ s₂ b) (ωCircle s₁ s₂ b) = boolSign s₂ := by
    obtain ⟨ψr, hψr⟩ := Quotient.exists_rep (ψCircle s₁ s₂ b)
    have hmem_p : (ψCircle s₁ s₂ b, ωCircle s₁ s₂ b) ∈ G.tangencySet p := (hψ_spec s₁ s₂ b).1
    have hside_p : G.circleSingSide p (ψCircle s₁ s₂ b) (ωCircle s₁ s₂ b) = boolSign s₁ :=
      (hψ_spec s₁ s₂ b).2
    rw [← hψr] at hmem_p hside_p
    change ((ψr : AddCircle (2 * Real.pi)),
      (ωReal s₁ s₂ b : AddCircle (2 * Real.pi))) ∈ _ at hmem_p
    change G.circleSingSide p (ψr : AddCircle (2 * Real.pi))
      (ωReal s₁ s₂ b : AddCircle (2 * Real.pi)) = _ at hside_p
    rw [G.coe_mem_tangencySet_iff] at hmem_p; rw [G.circleSingSide_coe] at hside_p
    have hn_p : G.nProjReal p ψr (ωReal s₁ s₂ b) = boolSign s₁ * G.r := by
      rw [G.nProjReal_eq_singSide_mul_r p hmem_p.1, hside_p]
    have hsin_ω : Real.sin (α - ωReal s₁ s₂ b) = cOf s₁ s₂ := by
      have hm := hcOf_mem s₁ s₂
      cases b <;> simp [ωReal, uOf, Real.sin_pi_sub, Real.sin_arcsin hm.1.le hm.2.le]
    have hn_q : G.nProjReal q ψr (ωReal s₁ s₂ b) = boolSign s₂ * G.r := by
      have hd := hndiff ψr (ωReal s₁ s₂ b); rw [hn_p, hsin_ω] at hd
      have hmul : d * cOf s₁ s₂ = (boolSign s₂ - boolSign s₁) * G.r := by
        dsimp [cOf]; field_simp [hd_pos.ne']
      linarith
    have hq_abs : |G.nProj q (ψCircle s₁ s₂ b) (ωCircle s₁ s₂ b)| = G.r := by
      rw [← hψr]
      change |G.nProj q (ψr : AddCircle (2 * Real.pi))
        (ωReal s₁ s₂ b : AddCircle (2 * Real.pi))| = G.r
      rw [G.nProj_coe, hn_q, abs_mul, abs_of_pos G.r_pos]
      rcases boolSign_mem_or s₂ with h | h <;> rw [h] <;> norm_num
    refine ⟨G.mem_tangencySet_of_abs_nProj_eq p q (hψ_spec s₁ s₂ b).1 hq_abs, ?_⟩
    rw [← hψr]
    change G.circleSingSide q (ψr : AddCircle (2 * Real.pi))
      (ωReal s₁ s₂ b : AddCircle (2 * Real.pi)) = boolSign s₂
    rw [G.circleSingSide_coe, G.singSide_apply, hn_q]; cases s₂
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [boolSign]; linarith [G.r_pos])
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by simp [boolSign]; linarith [G.r_pos]) h
  let toFun : Bool × Bool × Bool → ↥(G.tangencySet p ∩ G.tangencySet q) := fun x ↦
    ⟨(ψCircle x.1 x.2.1 x.2.2, ωCircle x.1 x.2.1 x.2.2),
      ⟨(hψ_spec x.1 x.2.1 x.2.2).1, (hq_mem x.1 x.2.1 x.2.2).1⟩⟩
  let invFun : ↥(G.tangencySet p ∩ G.tangencySet q) → Bool × Bool × Bool := fun τ ↦
    let s₁ := decide (0 ≤ G.nProj p τ.1.1 τ.1.2); let s₂ := decide (0 ≤ G.nProj q τ.1.1 τ.1.2)
    (s₁, s₂, decide (τ.1.2 = ((α - uOf s₁ s₂ : ℝ) : AddCircle (2 * Real.pi))))
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨s₁, s₂, b⟩
    have hs₁ := (G.decide_nonneg_nProj_eq_iff p _ _ s₁).mpr (hψ_spec s₁ s₂ b).2
    have hs₂ := (G.decide_nonneg_nProj_eq_iff q _ _ s₂).mpr (hq_mem s₁ s₂ b).2
    have hne : ((α - (Real.pi - uOf s₁ s₂) : ℝ) : AddCircle (2 * Real.pi)) ≠
        ((α - uOf s₁ s₂ : ℝ) : AddCircle (2 * Real.pi)) := fun heq ↦
      coe_arcsin_ne_pi_sub_arcsin (hcOf_mem s₁ s₂)
        (by simpa only [AddCircle.coe_sub, sub_right_inj] using heq.symm)
    have hb : decide (ωCircle s₁ s₂ b = ((α - uOf s₁ s₂ : ℝ) : AddCircle (2 * Real.pi))) = b := by
      cases b; exacts [decide_eq_false hne, decide_eq_true rfl]
    ext <;> dsimp [invFun, toFun]; exacts [hs₁, hs₂, by rw [hs₁, hs₂]; exact hb]
  · intro ⟨⟨ψc, ωc⟩, hτp, hτq⟩
    obtain ⟨ψr, rfl⟩ := Quotient.exists_rep ψc; obtain ⟨ωr, rfl⟩ := Quotient.exists_rep ωc
    let s₁ := decide (0 ≤ G.nProj p (ψr : AddCircle (2 * Real.pi)) (ωr : AddCircle (2 * Real.pi)))
    let s₂ := decide (0 ≤ G.nProj q (ψr : AddCircle (2 * Real.pi)) (ωr : AddCircle (2 * Real.pi)))
    have hside_p := (G.decide_nonneg_nProj_eq_iff p _ _ s₁).mp rfl
    have hside_q := (G.decide_nonneg_nProj_eq_iff q _ _ s₂).mp rfl
    have hsin_eq : Real.sin (α - ωr) = cOf s₁ s₂ := by
      have hp' := (G.coe_mem_tangencySet_iff p ψr ωr).mp hτp
      have hq' := (G.coe_mem_tangencySet_iff q ψr ωr).mp hτq
      rw [G.circleSingSide_coe] at hside_p hside_q; have hd := hndiff ψr ωr
      rw [G.nProjReal_eq_singSide_mul_r p hp'.1, hside_p, G.nProjReal_eq_singSide_mul_r q hq'.1,
        hside_q] at hd
      dsimp [cOf]; exact (eq_div_iff hd_pos.ne').mpr (by linarith)
    have hω_cases := (sin_sub_eq_iff_addCircle α ωr (cOf s₁ s₂) (hcOf_mem s₁ s₂)).mp hsin_eq
    let b := decide ((ωr : AddCircle (2 * Real.pi)) =
      ((α - uOf s₁ s₂ : ℝ) : AddCircle (2 * Real.pi)))
    have hω_eq : ωCircle s₁ s₂ b = (ωr : AddCircle (2 * Real.pi)) := by
      dsimp [ωCircle, ωReal]
      by_cases hb :
          (ωr : AddCircle (2 * Real.pi)) = ((α - uOf s₁ s₂ : ℝ) : AddCircle (2 * Real.pi))
      · rw [show b = true from decide_eq_true hb]; simp [hb]
      · rw [show b = false from decide_eq_false hb]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact (hω_cases.resolve_left hb).symm
    have hψ_uniq := (Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p
      (boolSign_mem_or s₁) (ωCircle s₁ s₂ b))).2
    have hψ_eq : ψCircle s₁ s₂ b = (ψr : AddCircle (2 * Real.pi)) :=
      (hψ_uniq (ψr : AddCircle (2 * Real.pi)) (by rw [hω_eq]; exact ⟨hτp, hside_p⟩)).symm
    ext1; exact Prod.ext hψ_eq hω_eq
/-- For distinct rods $p \ne q$, $\mathcal{T}_p \cap \mathcal{T}_q$ is finite. -/
theorem finite_inter_tangencySet (G : RodGeometry) {p q : Fin G.K} (hpq : p ≠ q) :
    (G.tangencySet p ∩ G.tangencySet q).Finite :=
  let ⟨e⟩ := G.equiv_inter_tangencySet hpq
  Set.finite_coe_iff.mp ((Equiv.finite_iff e).mp inferInstance)
/-- For distinct rods $p \ne q$, $|\mathcal{T}_p \cap \mathcal{T}_q| = 8$. -/
theorem ncard_inter_tangencySet_eq_eight (G : RodGeometry) {p q : Fin G.K} (hpq : p ≠ q) :
    (G.tangencySet p ∩ G.tangencySet q).ncard = 8 := by
  obtain ⟨e⟩ := G.equiv_inter_tangencySet hpq; have hfin := G.finite_inter_tangencySet hpq
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe]
  exact (Fintype.card_congr
    (e.trans (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset).symm)).symm.trans (by decide)
/-- Only finitely many tangencies in $\mathcal{T}_p$ fail to be simple. -/
theorem finite_tangencySet_diff_simpleTangencySet (G : RodGeometry) (p : Fin G.K) :
    (G.tangencySet p \ G.simpleTangencySet p).Finite := by
  rw [show G.tangencySet p \ G.simpleTangencySet p =
      ⋃ q : {q : Fin G.K // q ≠ p}, (G.tangencySet p ∩ G.tangencySet q) by
    ext τ; simp only [Set.mem_sdiff, G.mem_simpleTangencySet_iff, not_and, not_forall, not_not,
      Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨hτ, hnot⟩ ↦ let ⟨q, hqp, hq⟩ := hnot hτ; ⟨q, hqp, hτ, hq⟩,
      fun ⟨q, hqp, hτ, hq⟩ ↦ ⟨hτ, fun _ ↦ ⟨q, hqp, hq⟩⟩⟩]
  exact Set.finite_iUnion fun q ↦ G.finite_inter_tangencySet q.2.symm
/-- Each rod has infinitely many simple tangencies. -/
theorem simpleTangencySet_infinite (G : RodGeometry) (p : Fin G.K) :
    (G.simpleTangencySet p).Infinite := by
  rw [show G.simpleTangencySet p = G.tangencySet p \ (G.tangencySet p \ G.simpleTangencySet p) by
    ext τ; simp only [Set.mem_sdiff, G.mem_simpleTangencySet_iff]; tauto]
  exact (G.tangencySet_infinite p).sdiff (G.finite_tangencySet_diff_simpleTangencySet p)
/-- Each rod has at least one simple tangency: $\mathcal{S}_p \ne \emptyset$. -/
theorem simpleTangencySet_nonempty (G : RodGeometry) (p : Fin G.K) :
    (G.simpleTangencySet p).Nonempty := (G.simpleTangencySet_infinite p).nonempty
section AngularWindow
private lemma finite_omega_tangency_from_outerPt (G : RodGeometry) (q : Fin G.K) (ψ : ℝ) :
    {ωc : AddCircle (2 * Real.pi) |
      ((ψ : AddCircle (2 * Real.pi)), ωc) ∈ G.tangencySet q}.Finite := by
  let v := G.centers q - G.outerPt ψ; let b := ‖v‖
  have hb_gt : G.r < b := by
    have htri := norm_sub_norm_le (G.outerPt ψ) (G.centers q)
    rw [G.norm_outerPt, norm_sub_rev] at htri
    have hle : G.rOut - ‖G.centers q‖ ≤ b := by dsimp [b, v]; linarith
    linarith [G.centers_in_ball q]
  have hb_pos : 0 < b := G.r_pos.trans hb_gt
  let α := Classical.choose (exists_eq_norm_smul_dirVec v)
  have hα : v = b • dirVec α := Classical.choose_spec (exists_eq_norm_smul_dirVec v)
  have hn_eq (ω : ℝ) : G.nProjReal q ψ ω = b * Real.sin (α - ω) := by
    rw [G.nProjReal_apply]; change ⟪perpVec ω, v⟫_ℝ = b * Real.sin (α - ω)
    rw [hα, inner_smul_right, inner_perpVec_dirVec_eq_sin_sub]
  let c : ℝ := G.r / b; have hc_pos : 0 < c := div_pos G.r_pos hb_pos
  have hc_lt : c < 1 := (div_lt_one hb_pos).mpr hb_gt
  let u₁ := Real.arcsin c; let u₂ := Real.arcsin (-c)
  let S : Set (AddCircle (2 * Real.pi)) :=
    {((α - u₁ : ℝ) : AddCircle (2 * Real.pi)),
     ((α - (Real.pi - u₁) : ℝ) : AddCircle (2 * Real.pi)),
     ((α - u₂ : ℝ) : AddCircle (2 * Real.pi)),
     ((α - (Real.pi - u₂) : ℝ) : AddCircle (2 * Real.pi))}
  refine (by simp [S] : S.Finite).subset fun ωc hmem ↦ ?_
  obtain ⟨ω, rfl⟩ := Quotient.exists_rep ωc
  have hmem' := (G.coe_mem_tangencySet_iff q ψ ω).mp hmem; rw [hn_eq] at hmem'
  change (ω : AddCircle (2 * Real.pi)) ∈ S
  rcases abs_eq G.r_pos.le |>.mp hmem'.1 with hpos | hneg
  · rcases (sin_sub_eq_iff_addCircle α ω c ⟨by linarith, hc_lt⟩).mp
      ((eq_div_iff hb_pos.ne').mpr (by linarith)) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · have hsin : Real.sin (α - ω) = -c := by
      dsimp [c]; rw [← neg_div]; exact (eq_div_iff hb_pos.ne').mpr (by linarith)
    rcases (sin_sub_eq_iff_addCircle α ω (-c) ⟨by linarith, by linarith⟩).mp hsin with h1 | h2
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
/-- Existence of an isolated angular window around a tangency direction. -/
theorem exists_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      (∀ ω : ℝ, 0 < |ω - ω₀| → |ω - ω₀| < δ → ∀ q : Fin G.K,
        ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∉ G.tangencySet q) ∧
      (∀ ω : ℝ, |ω - ω₀| < δ → 0 < G.tProjReal m ψ ω ∧ ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0) := by
  let T : Set (AddCircle (2 * Real.pi)) :=
    (⋃ q : Fin G.K, {ωc : AddCircle (2 * Real.pi) |
      ((ψ : AddCircle (2 * Real.pi)), ωc) ∈ G.tangencySet q}) \ {(ω₀ : AddCircle (2 * Real.pi))}
  have hT_fin : T.Finite :=
    Set.Finite.sdiff (Set.finite_iUnion fun q ↦ G.finite_omega_tangency_from_outerPt q ψ)
  let Bad := Set.Ioo (ω₀ - Real.pi) (ω₀ + Real.pi) ∩
    (fun ω : ℝ ↦ (ω : AddCircle (2 * Real.pi))) ⁻¹' T
  have hBad_fin : Bad.Finite :=
    Set.Finite.of_finite_image (hT_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right))
      ((addCircle_injOn_Ioo ω₀).mono Set.inter_subset_left)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp hBad_fin.isClosed.isOpen_compl ω₀ (fun ⟨_, h⟩ ↦ h.2 rfl)
  have hτ_mem := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ
  have hopen_good :
      IsOpen ({ω : ℝ | 0 < G.tProjReal m ψ ω} ∩ {ω : ℝ | ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0}) :=
    (isOpen_Ioi.preimage ((G.continuous_tProjReal m).comp
      (continuous_const.prodMk continuous_id))).inter (isOpen_Iio.preimage
        (Continuous.inner (𝕜 := ℝ) continuous_const (contDiff_dirVec (n := 0)).continuous))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen_good ω₀
    ⟨hτ_mem.2, G.inner_outerPt_dirVec_neg_of_tangency m hτ_mem.1 hτ_mem.2⟩
  refine ⟨min δ₁ (min δ₂ (Real.pi / 2)), lt_min hδ₁ (lt_min hδ₂ (half_pos Real.pi_pos)),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self Real.pi_pos),
    fun ω hpos hlt q hq ↦ ?_, fun ω hlt ↦ hball₂ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hlt_pi : |ω - ω₀| < Real.pi := lt_of_lt_of_le hlt
    (((min_le_right _ _).trans (min_le_right _ _)).trans (half_lt_self Real.pi_pos).le)
  have hω_Ioo : ω ∈ Set.Ioo (ω₀ - Real.pi) (ω₀ + Real.pi) :=
    ⟨by linarith [(abs_lt.mp hlt_pi).1], by linarith [(abs_lt.mp hlt_pi).2]⟩
  have hωc_ne : (ω : AddCircle (2 * Real.pi)) ≠ (ω₀ : AddCircle (2 * Real.pi)) := fun heq ↦
    (fun h ↦ by simp [h] at hpos) (addCircle_injOn_Ioo ω₀ hω_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ heq)
  exact hball₁ (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hlt.trans_le (min_le_left _ _)))
    ⟨hω_Ioo, Set.mem_iUnion.mpr ⟨q, hq⟩, hωc_ne⟩
/-- Canonical angular window radius $\delta_\tau \in (0,\pi)$. -/
noncomputable def angularWindow (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) : ℝ := by
  classical
  exact if h : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m
  then Classical.choose (G.exists_angularWindow m h) else 1
private theorem angularWindow_eq_choose (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m) :
    G.angularWindow m ψ ω₀ = Classical.choose (G.exists_angularWindow m hτ) := by
  classical
  simp [angularWindow, hτ]
/-- Positivity $0 < \delta_\tau$ of the canonical angular window. -/
theorem angularWindow_pos (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    0 < G.angularWindow m ψ ω₀ := by
  classical
  rw [angularWindow]; split_ifs with h
  · exact (Classical.choose_spec (G.exists_angularWindow m h)).1
  · exact zero_lt_one
/-- Bound $\delta_\tau < \pi$ on the canonical angular window. -/
theorem angularWindow_lt_pi (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.angularWindow m ψ ω₀ < Real.pi := by
  classical
  rw [angularWindow]; split_ifs with h
  · exact (Classical.choose_spec (G.exists_angularWindow m h)).2.1
  · linarith [Real.two_le_pi]
/-- No direction in the punctured angular window is tangent to any rod. -/
theorem notMem_tangencySet_of_lt_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < G.angularWindow m ψ ω₀) (q : Fin G.K) :
    ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∉ G.tangencySet q := by
  rw [G.angularWindow_eq_choose m hτ] at hlt
  exact (Classical.choose_spec (G.exists_angularWindow m hτ)).2.2.1 ω hpos hlt q
/-- Positive parallel projection $t_m(\psi,\omega) > 0$ throughout the angular window. -/
theorem tProjReal_pos_of_lt_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hlt : |ω - ω₀| < G.angularWindow m ψ ω₀) : 0 < G.tProjReal m ψ ω := by
  rw [G.angularWindow_eq_choose m hτ] at hlt
  exact ((Classical.choose_spec (G.exists_angularWindow m hτ)).2.2.2 ω hlt).1
/-- Inward-pointing property $\langle x(\psi), \theta(\omega) \rangle < 0$ in the window. -/
theorem inner_outerPt_dirVec_neg_of_lt_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hlt : |ω - ω₀| < G.angularWindow m ψ ω₀) : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 := by
  rw [G.angularWindow_eq_choose m hτ] at hlt
  exact ((Classical.choose_spec (G.exists_angularWindow m hτ)).2.2.2 ω hlt).2
/-- Open angular interval $(\omega_0 - \delta_\tau, \omega_0 + \delta_\tau)$. -/
noncomputable def angularInterval (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) : Set ℝ :=
  Set.Ioo (ω₀ - G.angularWindow m ψ ω₀) (ω₀ + G.angularWindow m ψ ω₀)
/-- Unfolding of `RodGeometry.angularInterval`. -/
theorem angularInterval_def (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.angularInterval m ψ ω₀ =
      Set.Ioo (ω₀ - G.angularWindow m ψ ω₀) (ω₀ + G.angularWindow m ψ ω₀) := by rfl
/-- Membership characterization for `RodGeometry.angularInterval`. -/
@[simp, grind =] theorem mem_angularInterval_iff (G : RodGeometry) (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    ω ∈ G.angularInterval m ψ ω₀ ↔ |ω - ω₀| < G.angularWindow m ψ ω₀ := by
  rw [angularInterval_def, Set.mem_Ioo, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Openness of `RodGeometry.angularInterval`. -/
theorem isOpen_angularInterval (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    IsOpen (G.angularInterval m ψ ω₀) := by rw [angularInterval_def]; exact isOpen_Ioo
/-- Punctured angular window around $\omega_0$. -/
noncomputable def puncturedWindow (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) : Set ℝ :=
  G.angularInterval m ψ ω₀ \ {ω₀}
/-- Unfolding of `RodGeometry.puncturedWindow`. -/
theorem puncturedWindow_def (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.puncturedWindow m ψ ω₀ = G.angularInterval m ψ ω₀ \ {ω₀} := by rfl
/-- Membership characterization for `RodGeometry.puncturedWindow`. -/
@[simp, grind =] theorem mem_puncturedWindow_iff (G : RodGeometry) (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    ω ∈ G.puncturedWindow m ψ ω₀ ↔ 0 < |ω - ω₀| ∧ |ω - ω₀| < G.angularWindow m ψ ω₀ := by
  rw [puncturedWindow_def, Set.mem_sdiff, Set.mem_singleton_iff, mem_angularInterval_iff,
    abs_pos, sub_ne_zero, and_comm]
/-- Openness of `RodGeometry.puncturedWindow`. -/
theorem isOpen_puncturedWindow (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    IsOpen (G.puncturedWindow m ψ ω₀) := by
  rw [puncturedWindow_def]; exact (G.isOpen_angularInterval m ψ ω₀).sdiff isClosed_singleton
/-- No direction in `puncturedWindow` is tangent to any rod. -/
theorem notMem_tangencySet_of_mem_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hω : ω ∈ G.puncturedWindow m ψ ω₀) (q : Fin G.K) :
    ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∉ G.tangencySet q :=
  let h := (G.mem_puncturedWindow_iff m ψ ω₀ ω).mp hω
  G.notMem_tangencySet_of_lt_angularWindow m hτ h.1 h.2 q
/-- Positive parallel projection $t_m(\psi,\omega) > 0$ on `angularInterval`. -/
theorem tProjReal_pos_of_mem_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hω : ω ∈ G.angularInterval m ψ ω₀) : 0 < G.tProjReal m ψ ω :=
  G.tProjReal_pos_of_lt_angularWindow m hτ ((G.mem_angularInterval_iff m ψ ω₀ ω).mp hω)
/-- Inward-pointing property on `angularInterval`. -/
theorem inner_outerPt_dirVec_neg_of_mem_angularWindow (G : RodGeometry) (m : Fin G.K) {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    {ω : ℝ} (hω : ω ∈ G.angularInterval m ψ ω₀) : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 :=
  G.inner_outerPt_dirVec_neg_of_lt_angularWindow m hτ ((G.mem_angularInterval_iff m ψ ω₀ ω).mp hω)
end AngularWindow
/-- Orthogonality $\langle \theta(\omega_0), c_m - y_\tau \rangle = 0$ at tangency. -/
theorem inner_centers_sub_tangencyPoint_dirVec (G : RodGeometry) (m : Fin G.K) (ψ ω₀ : ℝ) :
    ⟪dirVec ω₀, G.centers m - G.tangencyPoint m ψ ω₀⟫_ℝ = 0 := by
  rw [G.centers_sub_tangencyPoint_eq_nProjReal m ψ ω₀, inner_smul_right, inner_dirVec_perpVec,
    mul_zero]
private lemma sign_const_of_ne_zero_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) : f x₁ < 0 ↔ f x₂ < 0 := by
  suffices h : ∀ u v, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u ≤ v → (f u < 0 ↔ f v < 0) by
    rcases le_total x₁ x₂ with hle | hle; exacts [h x₁ x₂ hx₁ hx₂ hle, (h x₂ x₁ hx₂ hx₁ hle).symm]
  intro u v hu hv huv; by_contra hnot
  have hprod : f u * f v < 0 := by
    rcases lt_or_gt_of_ne (hne u hu) with hu_n | hu_p <;>
      rcases lt_or_gt_of_ne (hne v hv) with hv_n | hv_p
    · exact absurd (by simp [hu_n, hv_n]) hnot
    · exact mul_neg_of_neg_of_pos hu_n hv_p
    · exact mul_neg_of_pos_of_neg hu_p hv_n
    · exact absurd (by simp [hu_p.not_gt, hv_p.not_gt]) hnot
  obtain ⟨w, hwIcc, hw0⟩ : (0 : ℝ) ∈ f '' Set.Icc u v := by
    rcases le_total (f u) (f v) with hle | hle
    · exact intermediate_value_Icc huv hf.continuousOn ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc' huv hf.continuousOn ⟨by nlinarith, by nlinarith⟩
  exact hne w ⟨hu.1.trans_le hwIcc.1, hwIcc.2.trans_lt hv.2⟩ hw0
/-- General window sign characterization of $G_m(\psi,\omega) < 0$. -/
theorem gFunReal_neg_iff_singSide_of_window (G : RodGeometry) (m : Fin G.K) {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hwin : ∀ ω' : ℝ, |ω' - ω₀| < δ → 0 < G.tProjReal m ψ ω')
    (hno : ∀ ω' : ℝ, 0 < |ω' - ω₀| → |ω' - ω₀| < δ →
      ((ψ : AddCircle (2 * Real.pi)), (ω' : AddCircle (2 * Real.pi))) ∉ G.tangencySet m)
    {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ) :
    G.gFunReal m ψ ω < 0 ↔ 0 < G.singSide m ψ ω₀ * (ω - ω₀) := by
  have hδ : 0 < δ := hpos.trans hlt; have hτ_mem := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ
  let f : ℝ → ℝ := fun ω' ↦ G.gFunReal m ψ ω'
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ω' ↦
    (G.analyticAt_gFunReal_omega m ψ ω').continuousAt
  have hf_ne : ∀ ω' : ℝ, 0 < |ω' - ω₀| → |ω' - ω₀| < δ → f ω' ≠ 0 := fun ω' hp hl hz ↦ by
    have hn : |G.nProjReal m ψ ω'| = G.r := by
      dsimp [f] at hz; rw [G.gFunReal_apply, sub_eq_zero] at hz
      exact (sq_eq_sq₀ (abs_nonneg _) G.r_pos.le).mp (by simpa [sq_abs] using hz)
    exact hno ω' hp hl ((G.coe_mem_tangencySet_iff m ψ ω').mpr ⟨hn, hwin ω' hl⟩)
  let s := G.singSide m ψ ω₀; have hs2 : s ^ 2 = 1 := G.singSide_sq m ψ ω₀
  have hκ_pos : 0 < 2 * G.r * G.tProjReal m ψ ω₀ :=
    mul_pos (mul_pos (by norm_num) G.r_pos) hτ_mem.2
  have hf₀ : f ω₀ = 0 := by dsimp [f]; rw [G.gFunReal_apply, ← sq_abs, hτ_mem.1, sub_self]
  have htend : Filter.Tendsto (fun ω' ↦ (-s) * ((ω' - ω₀)⁻¹ * f ω'))
      (nhdsWithin ω₀ {ω₀}ᶜ) (𝓝 (2 * G.r * G.tProjReal m ψ ω₀)) := by
    rw [show (fun ω' ↦ (-s) * ((ω' - ω₀)⁻¹ * f ω')) = fun ω' ↦ (-s) * slope f ω₀ ω' by
      ext ω'; simp [slope, hf₀, smul_eq_mul]]
    have hlim :=
      (hasDerivAt_iff_tendsto_slope.mp (G.hasDerivAt_gFunReal_omega m ψ ω₀)).const_mul (-s)
    have heq : (-s) * (-2 * G.nProjReal m ψ ω₀ * G.tProjReal m ψ ω₀) =
        2 * G.r * G.tProjReal m ψ ω₀ := by
      rw [G.nProjReal_eq_singSide_mul_r m hτ_mem.1]
      linear_combination (2 * G.r * G.tProjReal m ψ ω₀) * hs2
    rwa [heq] at hlim
  obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (isOpen_Ioi.mem_nhds hκ_pos))
  let r₀ := min (η / 2) (δ / 2); have hr₀_pos : 0 < r₀ := lt_min (half_pos hη_pos) (half_pos hδ)
  have hr₀_η : r₀ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
  have hr₀_δ : r₀ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hside_sign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : (s * ε) * f (ω₀ + ε * r₀) < 0 := by
    have hm : ω₀ + ε * r₀ ∈ Metric.ball ω₀ η ∩ ({ω₀}ᶜ : Set ℝ) := by
      rcases hε with rfl | rfl <;>
        exact ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq, abs_of_pos hr₀_pos] using hr₀_η),
          by intro h; rw [Set.mem_singleton_iff] at h; linarith⟩
    have hp : 0 < (-s) * ((ω₀ + ε * r₀ - ω₀)⁻¹ * f (ω₀ + ε * r₀)) := hball hm
    rcases hε with rfl | rfl
    · rw [show (-s) * ((ω₀ + 1 * r₀ - ω₀)⁻¹ * f (ω₀ + 1 * r₀)) =
        -(r₀⁻¹ * ((s * 1) * f (ω₀ + 1 * r₀))) by ring, neg_pos] at hp
      nlinarith [inv_pos.mpr hr₀_pos]
    · rw [show (-s) * ((ω₀ + (-1) * r₀ - ω₀)⁻¹ * f (ω₀ + (-1) * r₀)) =
        -(r₀⁻¹ * ((s * (-1)) * f (ω₀ + (-1) * r₀))) by ring, neg_pos] at hp
      nlinarith [inv_pos.mpr hr₀_pos]
  have hω_Ioo := abs_lt.mp hlt
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hpos)) with hlt_ω | hgt_ω
  · have hsp : 0 < s * f (ω₀ - r₀) := by
      have := hside_sign (-1) (Or.inr rfl); ring_nf at this ⊢; linarith
    have hconst := sign_const_of_ne_zero_Ioo hf_cont (a := ω₀ - δ) (b := ω₀)
      (x₁ := ω) (x₂ := ω₀ - r₀) ⟨by linarith [hω_Ioo.1], hlt_ω⟩ ⟨by linarith, by linarith⟩
      (fun x hx ↦ hf_ne x (abs_pos.mpr (by linarith [hx.2]))
        (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have h1 : f (ω₀ - r₀) < 0 ↔ s < 0 := ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
    have h2 : 0 < s * (ω - ω₀) ↔ s < 0 :=
      ⟨fun _ ↦ by nlinarith, fun hs ↦ mul_pos_of_neg_of_neg hs (by linarith)⟩
    exact hconst.trans (h1.trans h2.symm)
  · have hsn : s * f (ω₀ + r₀) < 0 := by
      have := hside_sign 1 (Or.inl rfl); ring_nf at this ⊢; linarith
    have hconst := sign_const_of_ne_zero_Ioo hf_cont (a := ω₀) (b := ω₀ + δ)
      (x₁ := ω) (x₂ := ω₀ + r₀) ⟨hgt_ω, by linarith [hω_Ioo.2]⟩ ⟨by linarith, by linarith⟩
      (fun x hx ↦ hf_ne x (abs_pos.mpr (by linarith [hx.1]))
        (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have h1 : f (ω₀ + r₀) < 0 ↔ 0 < s := ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
    have h2 : 0 < s * (ω - ω₀) ↔ 0 < s :=
      ⟨fun _ ↦ by nlinarith, fun hs ↦ mul_pos hs (by linarith)⟩
    exact hconst.trans (h1.trans h2.symm)
/-- General window characterization of $(L(\psi,\omega) \cap B_m) \ne \emptyset$. -/
theorem boundaryLine_inter_rodBall_iff_singSide_of_window (G : RodGeometry) (m : Fin G.K)
    {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hwin : ∀ ω' : ℝ, |ω' - ω₀| < δ → 0 < G.tProjReal m ψ ω')
    (hno : ∀ ω' : ℝ, 0 < |ω' - ω₀| → |ω' - ω₀| < δ →
      ((ψ : AddCircle (2 * Real.pi)), (ω' : AddCircle (2 * Real.pi))) ∉ G.tangencySet m)
    {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ) :
    (G.boundaryLine ψ ω ∩ G.rodBall m).Nonempty ↔ 0 < G.singSide m ψ ω₀ * (ω - ω₀) := by
  rw [G.boundaryLine_inter_rodBall_nonempty_iff, ← G.gFunReal_lt_zero_iff]
  exact G.gFunReal_neg_iff_singSide_of_window m hτ hwin hno hpos hlt
/-- General window characterization of $G_m(\psi,\omega) > 0$. -/
theorem gFunReal_pos_iff_singSide_of_window (G : RodGeometry) (m : Fin G.K) {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hwin : ∀ ω' : ℝ, |ω' - ω₀| < δ → 0 < G.tProjReal m ψ ω')
    (hno : ∀ ω' : ℝ, 0 < |ω' - ω₀| → |ω' - ω₀| < δ →
      ((ψ : AddCircle (2 * Real.pi)), (ω' : AddCircle (2 * Real.pi))) ∉ G.tangencySet m)
    {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ) :
    0 < G.gFunReal m ψ ω ↔ G.singSide m ψ ω₀ * (ω - ω₀) < 0 := by
  have hg_ne : G.gFunReal m ψ ω ≠ 0 := fun hz ↦
    hno ω hpos hlt ((G.coe_mem_tangencySet_iff m ψ ω).mpr
      ⟨(sq_eq_sq₀ (abs_nonneg _) G.r_pos.le).mp (by
        rw [G.gFunReal_apply, sub_eq_zero] at hz; simpa [sq_abs] using hz), hwin ω hlt⟩)
  have hs_ne := mul_ne_zero (G.singSide_ne_zero m ψ ω₀) (abs_pos.mp hpos)
  have hneg := G.gFunReal_neg_iff_singSide_of_window m hτ hwin hno hpos hlt
  exact ⟨fun hg ↦ lt_of_le_of_ne (not_lt.mp fun hp ↦ hg.not_gt (hneg.mpr hp)) hs_ne,
    fun hs ↦ lt_of_le_of_ne (not_lt.mp fun hn ↦ hs.not_gt (hneg.mp hn)) hg_ne.symm⟩
/-- Sign characterization $G_m(\psi,\omega) < 0 \iff \epsilon_\tau(\omega - \omega_0) > 0$ inside
any valid subwindow $\delta \le \delta_\tau$. -/
theorem gFunReal_neg_iff_singSide (G : RodGeometry) (m : Fin G.K) {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hδ : δ ≤ G.angularWindow m ψ ω₀) {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ) :
    G.gFunReal m ψ ω < 0 ↔ 0 < G.singSide m ψ ω₀ * (ω - ω₀) :=
  G.gFunReal_neg_iff_singSide_of_window m hτ
    (fun _ h ↦ G.tProjReal_pos_of_lt_angularWindow m hτ (h.trans_le hδ))
    (fun _ hp hl ↦ G.notMem_tangencySet_of_lt_angularWindow m hτ hp (hl.trans_le hδ) m) hpos hlt
/-- Singular-side intersection characterization inside any subwindow $\delta \le \delta_\tau$. -/
theorem boundaryLine_inter_rodBall_iff_singSide (G : RodGeometry) (m : Fin G.K) {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hδ : δ ≤ G.angularWindow m ψ ω₀) {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ) :
    (G.boundaryLine ψ ω ∩ G.rodBall m).Nonempty ↔ 0 < G.singSide m ψ ω₀ * (ω - ω₀) := by
  rw [G.boundaryLine_inter_rodBall_nonempty_iff, ← G.gFunReal_lt_zero_iff]
  exact G.gFunReal_neg_iff_singSide m hτ hδ hpos hlt
/-- Non-intersecting side: when $\epsilon_\tau(\omega - \omega_0) < 0$ inside any subwindow
$\delta \le \delta_\tau$, $L(\psi,\omega)$ is disjoint from $\overline{B_m}$. -/
theorem boundaryLine_disjoint_rodClosedBall_of_singSide (G : RodGeometry) (m : Fin G.K)
    {ψ ω₀ δ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet m)
    (hδ : δ ≤ G.angularWindow m ψ ω₀) {ω : ℝ} (hpos : 0 < |ω - ω₀|) (hlt : |ω - ω₀| < δ)
    (hside : G.singSide m ψ ω₀ * (ω - ω₀) < 0) :
    Disjoint (G.boundaryLine ψ ω) (G.rodClosedBall m) := by
  rw [G.boundaryLine_disjoint_rodClosedBall_iff, ← G.gFunReal_pos_iff]
  exact (G.gFunReal_pos_iff_singSide_of_window m hτ
    (fun _ h ↦ G.tProjReal_pos_of_lt_angularWindow m hτ (h.trans_le hδ))
    (fun _ hp hl ↦ G.notMem_tangencySet_of_lt_angularWindow m hτ hp (hl.trans_le hδ) m)
    hpos hlt).mpr hside
end RodGeometry
end Papers.arxiv_2610_26276
