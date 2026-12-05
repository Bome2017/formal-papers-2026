module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31113.ZeroOrderUniqueness

/-!
# Piecewise Constant Source Vanishing, $H_\alpha$ Equivalence, and Orthogonal Smoothing

Formalizes piecewise constant temporal source vanishing under $H_\theta$ fractional-derivative
regularity (together with open-subinterval versus half-open step-function sharpness), the
equivalence between $p \in L^2(0, T; \mathbb{k})$ and $H_\alpha(0, T; \mathbb{k})$ scalar-product
observations for solutions of $\partial_t^\alpha u = -A u + p f$, and the
$H_{2\alpha - \varepsilon}(0, T; \mathbb{k})$ smoothing effect when
$\langle \psi, f \rangle_{\mathbb{k}} = 0$, from `main.tex`
(`arXiv:2606.31113`).

## Main declarations

- `Papers.«arxiv-2606.31113».ae_eq_zero_of_isPiecewiseConstantOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ico_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».exists_isPiecewiseConstantOn_memRLSobolev_rlDeriv_ne_zero`:
  almost-everywhere vanishing for open-subinterval piecewise constant sources, pointwise vanishing
  on $[0, T)$ and $(0, T)$ for half-open step functions, and interior-breakpoint spike sharpness.
- `Papers.«arxiv-2606.31113».rlDeriv_self_inner_sub_rlDeriv_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».exists_isFractionalEvolutionSol_and_memRLSobolev_inner_iff_memLp`:
  recovery of $\langle \psi, f \rangle_{\mathbb{k}} p$ from
  $\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} -
  \partial_t^\alpha R_{p, \alpha}$ and equivalence between $p \in L^2(0, T; \mathbb{k})$ and
  $H_\alpha(0, T; \mathbb{k})$ scalar-product observations of forward solutions when
  $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$.
- `Papers.«arxiv-2606.31113».memRLSobolev_inner_fractionalEvolutionSol_of_inner_eq_zero`,
  `Papers.«arxiv-2606.31113».harmonicMulOp_memRLSobolev_inner_orth_witness`:
  $H_{2\alpha - \varepsilon}(0, T; \mathbb{k})$ smoothing for $0 < \varepsilon < 2\alpha$ when
  $\langle \psi, f \rangle_{\mathbb{k}} = 0$, and intended-domain non-vacuity witness on
  `LinearPMap.harmonicMulOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, Section 1,
lines 447--464; Section `\ref{sec4}`, lines 962--977):
- `\ref{cor2}` and piecewise-constancy definition (lines 447--455, 962--968, generalized to
  $1/2 < \alpha < 2$, $1/2 < \theta$; open-subinterval constancy leaves interior breakpoints
  unconstrained in Lebesgue integrals, yielding a.e. vanishing under `IsPiecewiseConstantOn`,
  pointwise vanishing on $[0, T)$ / $(0, T)$ under half-open `IsPiecewiseConstantIcoOn`, and
  sharpness on breakpoint spikes):
  `Papers.«arxiv-2606.31113».ae_eq_zero_of_isPiecewiseConstantOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ico_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».eq_zero_on_Ioo_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv`,
  `Papers.«arxiv-2606.31113».exists_isPiecewiseConstantOn_memRLSobolev_rlDeriv_ne_zero`.
- Prose $H_\alpha(0, T)$ / $L^2(0, T)$ equivalence and Lemma `\ref{lem3}` recovery (lines 457--458):
  `Papers.«arxiv-2606.31113».rlDeriv_self_inner_sub_rlDeriv_remOrderOne_ae`,
  `Papers.«arxiv-2606.31113».exists_isFractionalEvolutionSol_and_memRLSobolev_inner_iff_memLp`.
- `\ref{prop1}` (lines 459--464, 971--977, formalized for $0 < \alpha < 2$ and
  $0 < \varepsilon < 2\alpha$ matching $\gamma \in (0, 2\alpha)$ on line 976):
  `Papers.«arxiv-2606.31113».memRLSobolev_inner_fractionalEvolutionSol_of_inner_eq_zero`,
  `Papers.«arxiv-2606.31113».harmonicMulOp_memRLSobolev_inner_orth_witness`.

-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Piecewise Constant Sources and $H_\alpha$ / $L^2$ Source Recovery -/

section PiecewiseConstantAndRecovery

private lemma isPiecewiseConstantOn_memLp {𝕜 : Type*} [RCLike 𝕜] {T : ℝ}
    {p : ℝ → 𝕜} (hp : IsPiecewiseConstantOn T p) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  rw [isPiecewiseConstantOn_iff] at hp
  rcases hp with ⟨N, t, _, ht0, htN, hmono, hconst⟩
  let q : ℝ → 𝕜 := fun x ↦
    if x ∈ Ioo 0 T then
      ∑ k : Fin N, if x ∈ Ioo (t k.castSucc) (t k.succ) then (hconst k).choose else 0
    else 0
  have hq_meas : Measurable q := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite measurableSet_Ioo measurable_const measurable_const
  let B : ℝ := ∑ k : Fin N, ‖(hconst k).choose‖
  have hq_bd : ∀ x, ‖q x‖ ≤ B := fun x ↦ by
    dsimp only [q]
    split_ifs
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_zero]; exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hq_mem : MemLp q 2 (volume.restrict (Ioo 0 T)) := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact MemLp.of_bound hq_meas.aestronglyMeasurable B (Eventually.of_forall hq_bd)
  have h_ae : p =ᵐ[volume.restrict (Ioo 0 T)] q := by
    let S : Set ℝ := ⋃ j : Fin (N + 1), {t j}
    have hS_null : volume S = 0 := measure_iUnion_null fun j ↦ measure_singleton (t j)
    have hae_not : ∀ᵐ x ∂volume, x ∉ S :=
      ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hS_null)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_not] with x hx hxS
    have hx_not_pt : ∀ j : Fin (N + 1), x ≠ t j := fun j hj ↦
      hxS (mem_iUnion.mpr ⟨j, mem_singleton_iff.mpr hj⟩)
    obtain ⟨k, hk⟩ := IsPiecewiseConstantIcoOn.exists_mem_Ico ht0 htN (Ioo_subset_Ico_self hx)
    have hk_oo : x ∈ Ioo (t k.castSucc) (t k.succ) :=
      ⟨lt_of_le_of_ne hk.1 (hx_not_pt k.castSucc).symm, hk.2⟩
    have hq_val : q x = (hconst k).choose := by
      dsimp only [q]
      rw [ite_eq_left hx, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · exact ite_eq_left hk_oo
      · intro j _ hjk
        refine ite_eq_right fun hj_oo ↦ ?_
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : t j.succ ≤ t k.castSucc :=
            hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          linarith [hj_oo.2, hk_oo.1]
        · have hle : t k.succ ≤ t j.castSucc :=
            hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          linarith [hk_oo.2, hj_oo.1]
    rw [hq_val]
    exact (hconst k).choose_spec x hk_oo
  exact hq_mem.ae_eq h_ae.symm

/-- Almost-everywhere vanishing for piecewise constant sources: if $1/2 < \alpha < 2$,
$1/2 < \theta$, $T > 0$, $\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne
0$, $p$ is piecewise constant on open subintervals $(t_k, t_{k+1})$ of $(0, T)$, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$, then $p = 0$ a.e. on $(0, T)$. -/
theorem ae_eq_zero_of_isPiecewiseConstantOn_of_memRLSobolev_rlDeriv {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 < T) (f : X) (ψ : A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp_pw : IsPiecewiseConstantOn T p)
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    p =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hp_mem : MemLp p 2 (volume.restrict (Ioo 0 T)) := isPiecewiseConstantOn_memLp hp_pw
  obtain ⟨γ, hγ_half, hp_sob⟩ := memRLSobolev_of_memRLSobolev_rlDeriv_inner
    A hA hpos hinv hα hα2 hθ hT.le f ψ hfψ hp_mem hsob
  obtain ⟨v, hv_cont, hv0, hpv⟩ := exists_continuousOn_eq_ae_of_memRLSobolev hγ_half hT.le hp_sob
  rw [isPiecewiseConstantOn_iff] at hp_pw
  rcases hp_pw with ⟨N, t, _, ht0, htN, hmono, hconst⟩
  have hsub_eq : ∀ k : Fin N, ∀ x ∈ Ioo (t k.castSucc) (t k.succ), v x = (hconst k).choose := by
    intro k
    have h0le : 0 ≤ t k.castSucc := ht0 ▸ hmono.monotone (Fin.zero_le _)
    have hleT : t k.succ ≤ T := htN ▸ hmono.monotone (Fin.le_last _)
    have hsub_oo : Ioo (t k.castSucc) (t k.succ) ⊆ Ioo 0 T := fun x hx ↦
      ⟨h0le.trans_lt hx.1, hx.2.trans_le hleT⟩
    have hae_k : v =ᵐ[volume.restrict (Ioo (t k.castSucc) (t k.succ))]
        fun _ ↦ (hconst k).choose := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hpv,
        ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
      rw [← hx, (hconst k).choose_spec x hx_mem]
    exact Measure.eqOn_open_of_ae_eq hae_k isOpen_Ioo
      (hv_cont.mono (hsub_oo.trans Ioo_subset_Icc_self)) continuousOn_const
  have hconst_zero : ∀ k : ℕ, (hk : k < N) → (hconst ⟨k, hk⟩).choose = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have ht_pos : 0 < t ⟨1, by omega⟩ := ht0 ▸ hmono (Fin.mk_lt_mk.mpr zero_lt_one)
      have hlim : Tendsto v (𝓝[Ioo 0 (t ⟨1, by omega⟩)] 0) (𝓝 (v 0)) :=
        (hv_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)).mono_left
          (nhdsWithin_mono 0 fun x hx ↦ ⟨hx.1.le, hx.2.le.trans
            (htN ▸ hmono.monotone (Fin.le_last _))⟩)
      have hc_lim : Tendsto v (𝓝[Ioo 0 (t ⟨1, by omega⟩)] 0) (𝓝 (hconst ⟨0, hk⟩).choose) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hsub_eq ⟨0, hk⟩ x (by simpa [ht0] using hx)).symm
      have : NeBot (𝓝[Ioo 0 (t ⟨1, by omega⟩)] 0) := by
        rw [nhdsWithin_Ioo_eq_nhdsGT ht_pos]; infer_instance
      exact (tendsto_nhds_unique hc_lim hlim).trans hv0
    | succ m ih =>
      intro hm1
      have hm : m < N := Nat.lt_of_succ_lt hm1
      have hc_prev : (hconst ⟨m, hm⟩).choose = 0 := ih hm
      let a : ℝ := t ⟨m + 1, by omega⟩
      have ha_mem : a ∈ Icc 0 T :=
        ⟨ht0 ▸ hmono.monotone (Fin.zero_le _), htN ▸ hmono.monotone (Fin.le_last _)⟩
      have h0m : (0 : ℝ) ≤ t ⟨m, by omega⟩ := ht0 ▸ hmono.monotone (Fin.zero_le _)
      have hlt1 : t ⟨m, by omega⟩ < a := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hlt2 : a < t ⟨m + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (m + 1)))
      have hlim_left : Tendsto v (𝓝[Ioo (t ⟨m, by omega⟩) a] a) (𝓝 (v a)) :=
        (hv_cont.continuousWithinAt ha_mem).mono_left
          (nhdsWithin_mono a fun x hx ↦ ⟨h0m.trans hx.1.le, hx.2.le.trans ha_mem.2⟩)
      have hlim_right : Tendsto v (𝓝[Ioo a (t ⟨m + 2, by omega⟩)] a) (𝓝 (v a)) :=
        (hv_cont.continuousWithinAt ha_mem).mono_left (nhdsWithin_mono a fun x hx ↦
          ⟨ha_mem.1.trans hx.1.le, hx.2.le.trans (htN ▸ hmono.monotone (Fin.le_last _))⟩)
      have hva_zero : v a = 0 := by
        have hc1 : Tendsto v (𝓝[Ioo (t ⟨m, by omega⟩) a] a) (𝓝 (0 : 𝕜)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [hsub_eq ⟨m, hm⟩ x hx, hc_prev]
        have : NeBot (𝓝[Ioo (t ⟨m, by omega⟩) a] a) := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hlt1]; infer_instance
        exact tendsto_nhds_unique hlim_left hc1
      have hc2 : Tendsto v (𝓝[Ioo a (t ⟨m + 2, by omega⟩)] a)
          (𝓝 (hconst ⟨m + 1, hm1⟩).choose) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hsub_eq ⟨m + 1, hm1⟩ x hx).symm
      have : NeBot (𝓝[Ioo a (t ⟨m + 2, by omega⟩)] a) := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hlt2]; infer_instance
      exact (tendsto_nhds_unique hc2 hlim_right).trans hva_zero
  let S : Set ℝ := ⋃ j : Fin (N + 1), {t j}
  have hS_null : volume S = 0 := measure_iUnion_null fun j ↦ measure_singleton (t j)
  have hae_not : ∀ᵐ x ∂volume, x ∉ S :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hS_null)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_not] with x hx hxS
  have hx_not_pt : ∀ j : Fin (N + 1), x ≠ t j := fun j hj ↦
    hxS (mem_iUnion.mpr ⟨j, mem_singleton_iff.mpr hj⟩)
  obtain ⟨k, hk⟩ := IsPiecewiseConstantIcoOn.exists_mem_Ico ht0 htN (Ioo_subset_Ico_self hx)
  rw [(hconst k).choose_spec x ⟨lt_of_le_of_ne hk.1 (hx_not_pt k.castSucc).symm, hk.2⟩,
    hconst_zero k.val k.isLt]
  rfl

/-- Pointwise vanishing on $[0, T)$ for half-open piecewise constant sources: if
$1/2 < \alpha < 2$, $1/2 < \theta$, $T > 0$, $\psi \in \mathcal{D}(A)$ with
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, $p$ satisfies `IsPiecewiseConstantIcoOn T p`, and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$, then $p(x) = 0$ for all $x \in [0, T)$. -/
theorem eq_zero_on_Ico_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 < T) (f : X) (ψ : A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp_pw : IsPiecewiseConstantIcoOn T p)
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    ∀ x ∈ Ico 0 T, p x = 0 := by
  have hp_ae := ae_eq_zero_of_isPiecewiseConstantOn_of_memRLSobolev_rlDeriv A hA hpos hinv
    hα hα2 hθ hT f ψ hfψ hp_pw.isPiecewiseConstantOn hsob
  rw [isPiecewiseConstantIcoOn_iff] at hp_pw
  rcases hp_pw with ⟨N, t, _, ht0, htN, hmono, hconst⟩
  intro x hx
  obtain ⟨k, hk⟩ := IsPiecewiseConstantIcoOn.exists_mem_Ico ht0 htN hx
  obtain ⟨c, hc⟩ := hconst k
  have hsub : Ioo (t k.castSucc) (t k.succ) ⊆ Ioo 0 T := by
    have h0le : 0 ≤ t k.castSucc := ht0 ▸ hmono.monotone (Fin.zero_le _)
    have hleT : t k.succ ≤ T := htN ▸ hmono.monotone (Fin.le_last _)
    exact fun y hy ↦ ⟨h0le.trans_lt hy.1, hy.2.trans_le hleT⟩
  have hae_k := ae_restrict_of_ae_restrict_of_subset hsub hp_ae
  have hc_ae : (fun _ : ℝ ↦ c) =ᵐ[volume.restrict (Ioo (t k.castSucc) (t k.succ))] 0 := by
    filter_upwards [hae_k, ae_restrict_mem measurableSet_Ioo] with y hy hy_mem
    rw [← hc y (Ioo_subset_Ico_self hy_mem), hy]
  have hc0 : c = 0 := by
    have hlt : t k.castSucc < t k.succ := hmono k.castSucc_lt_succ
    have heq := Measure.eqOn_open_of_ae_eq hc_ae isOpen_Ioo continuousOn_const continuousOn_const
    exact @heq ((t k.castSucc + t k.succ) / 2) ⟨by linarith, by linarith⟩
  rw [hc x hk, hc0]

/-- Pointwise vanishing on $(0, T)$ under `IsPiecewiseConstantIcoOn T p` and
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, T;
\mathbb{k})$ ($1/2 < \alpha < 2$, $1/2 < \theta$, $T > 0$). -/
theorem eq_zero_on_Ioo_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α θ T : ℝ} (hα : 1 / 2 < α) (hα2 : α < 2)
    (hθ : 1 / 2 < θ) (hT : 0 < T) (f : X) (ψ : A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp_pw : IsPiecewiseConstantIcoOn T p)
    (hsob : MemRLSobolev θ T
      (rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜))) :
    ∀ x ∈ Ioo 0 T, p x = 0 := fun x hx ↦
  eq_zero_on_Ico_of_isPiecewiseConstantIcoOn_of_memRLSobolev_rlDeriv A hA hpos hinv
    hα hα2 hθ hT f ψ hfψ hp_pw hsob x (Ioo_subset_Ico_self hx)

/-- Sharpness of half-open versus open-subinterval piecewise constancy: for any $\alpha > 0$,
$\theta \in \mathbb{R}$, positive-definite self-adjoint operator $A$ with compact inverse,
$f \in X$, and $\psi \in \mathcal{D}(A)$, there exists $p$ satisfying `IsPiecewiseConstantOn 2 p`
and $\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} \in H_\theta(0, 2;
\mathbb{k})$ that is nonzero at an interior breakpoint in $(0, 2)$. -/
theorem exists_isPiecewiseConstantOn_memRLSobolev_rlDeriv_ne_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α : ℝ} (hα : 0 < α) (θ : ℝ) (f : X) (ψ : A.domain) :
    ∃ p : ℝ → 𝕜, IsPiecewiseConstantOn (2 : ℝ) p ∧
      MemRLSobolev θ 2
        (rlDeriv α 2 (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)) ∧
      ∃ t ∈ Ioo (0 : ℝ) 2, p t ≠ 0 := by
  obtain ⟨p, hp_pw, hp_ae, hp1⟩ := exists_isPiecewiseConstantOn_ae_zero_ne_zero (𝕜 := 𝕜)
  have hu_ae : (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 2)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsol0 : fractionalEvolutionSol A hA hpos hinv α f p t = 0 := by
      rw [fractionalEvolutionSol_def]
      have h0 : (fun n : ℕ ↦ causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f) = 0 := by
        ext n
        have hc0 : causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t = 0 := by
          rw [causalConv_def]
          refine integral_eq_zero_of_ae ?_
          have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hs1
          rw [hp_ae s ⟨hs.1, hs.2.trans ht.2⟩ hs1, smul_zero, Pi.zero_apply]
        rw [hc0, zero_smul, Pi.zero_apply]
      rw [h0]; exact tsum_zero
    rw [hsol0, inner_zero_right, Pi.zero_apply]
  have hrl_ae : rlDeriv α 2 (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 2)] 0 :=
    (rlDeriv_congr_ae hα hu_ae).trans (rlDeriv_zero_ae hα)
  exact ⟨p, hp_pw, (MemRLSobolev.zero θ 2).congr_ae hrl_ae.symm, 1, ⟨zero_lt_one, one_lt_two⟩, hp1⟩

/-- For $0 < \alpha < 2$, $0 \le T$, $\psi \in \mathcal{D}(A)$, and
$p \in L^2(0, T; \mathbb{k})$, both $\langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}}$ and
$R_{p, \alpha}$ belong to $H_\alpha(0, T; \mathbb{k})$, and the weighted source
$t \mapsto \langle \psi, f \rangle_{\mathbb{k}} p(t)$ is recovered in $L^2(0, T; \mathbb{k})$ as
$\partial_t^\alpha \langle \psi, u_{p, \alpha} \rangle_{\mathbb{k}} -
\partial_t^\alpha R_{p, \alpha}$ almost everywhere on $(0, T)$. -/
theorem rlDeriv_self_inner_sub_rlDeriv_remOrderOne_ae {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    MemRLSobolev α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜) ∧
      MemRLSobolev α T (remOrderOne A hA hpos hinv α p f (ψ : X)) ∧
      (fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t) =ᵐ[volume.restrict (Ioo 0 T)]
        rlDeriv α T (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜) -
          rlDeriv α T (remOrderOne A hA hpos hinv α p f (ψ : X)) := by
  refine ⟨memRLSobolev_inner_fractionalEvolutionSol A hA hpos hinv hα hα2 hα le_rfl hT f ψ hp,
    memRLSobolev_remOrderOne A hA hpos hinv hα hα2 hα (by linarith) hT p f ψ hp, ?_⟩
  filter_upwards [rlDeriv_self_inner_eq_add_rlDeriv_remOrderOne_ae A hA hpos hinv hα hα2 hT
    f ψ hp] with t ht
  simp only [Pi.sub_apply]
  rw [ht, Pi.add_apply, add_sub_cancel_right]

/-- Equivalence between $p \in L^2(0, T; \mathbb{k})$ and existence of a forward evolution solution
$u$ whose scalar-product observation $t \mapsto \langle \psi, u(t) \rangle_{\mathbb{k}}$ belongs to
$H_\alpha(0, T; \mathbb{k})$, for $0 < \alpha < 2$, $0 \le T$, $\psi \in \mathcal{D}(A)$, and
$\langle \psi, f \rangle_{\mathbb{k}} \ne 0$. -/
theorem exists_isFractionalEvolutionSol_and_memRLSobolev_inner_iff_memLp {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} :
    (∃ u : ℝ → X, IsFractionalEvolutionSol A α T f p u ∧
        MemRLSobolev α T (fun t ↦ ⟪(ψ : X), u t⟫_𝕜)) ↔
      MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  constructor
  · rintro ⟨u, hu_sol, _⟩
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
    let μ := volume.restrict (Ioo 0 T)
    rw [isFractionalEvolutionSol_iff] at hu_sol
    obtain ⟨hu_sob, w, hw_mem, _, hrl_u⟩ := hu_sol
    have hcomm := rlDeriv_inner_ae (𝕜 := 𝕜) hα (ψ : X) hu_sob
    let d : ℝ → 𝕜 := rlDeriv α T (fun t ↦ ⟪(ψ : X), u t⟫_𝕜)
    have hd_mem : MemLp d 2 μ := memLp_rlDeriv α T _
    let L : X →L[ℝ] 𝕜 := (innerSL 𝕜 (ψ : X)).restrictScalars ℝ
    have hw_inner : MemLp (fun t ↦ ⟪(ψ : X), w t⟫_𝕜) 2 μ := L.comp_memLp' hw_mem
    have hp_ae : (fun t ↦ (⟪(ψ : X), f⟫_𝕜)⁻¹ * (d t + ⟪(ψ : X), w t⟫_𝕜)) =ᵐ[μ] p := by
      filter_upwards [hcomm, hrl_u] with t ht1 ht2
      dsimp only [d]
      rw [ht1, ht2, inner_add_right, inner_neg_right, inner_smul_right]
      have hring : -⟪(ψ : X), w t⟫_𝕜 + p t * ⟪(ψ : X), f⟫_𝕜 + ⟪(ψ : X), w t⟫_𝕜 =
          ⟪(ψ : X), f⟫_𝕜 * p t := by ring
      rw [hring, inv_mul_cancel_left₀ hfψ]
    exact ((hd_mem.add hw_inner).const_mul (⟪(ψ : X), f⟫_𝕜)⁻¹).ae_eq hp_ae
  · intro hp
    exact ⟨fractionalEvolutionSol A hA hpos hinv α f p,
      isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT f hp,
      memRLSobolev_inner_fractionalEvolutionSol A hA hpos hinv hα hα2 hα le_rfl hT f ψ hp⟩

end PiecewiseConstantAndRecovery

/-! ### 2. $H_{2\alpha - \varepsilon}$ Smoothing Under $\langle \psi, f \rangle_{\mathbb{k}} = 0$ -/

section OrthogonalSmoothing

private lemma harmonicMulOp_single_add_sub_orth :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    let e₁ : X := lp.single 2 1 (1 : ℝ)
    ⟪e₀ + e₁, e₀ - e₁⟫_ℝ = 0 := by
  intro X e₀ e₁
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [lp.inner_single_left, lp.single_apply_self, real_inner_self_eq_norm_sq, norm_one, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [lp.inner_single_left, lp.single_apply_self, real_inner_self_eq_norm_sq, norm_one, one_pow]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [lp.inner_single_left]
    have h0 : (e₁ : ℕ → ℝ) 0 = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) (by decide : (0 : ℕ) ≠ 1)
    rw [h0, inner_zero_right]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  rw [inner_add_left, inner_sub_right, inner_sub_right, h00, h01, h10, h11]
  ring

/-- Orthogonal smoothing into $H_{2\alpha - \varepsilon}(0, T; \mathbb{k})$: if $0 < \alpha < 2$,
$0 \le T$, $\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} = 0$,
$p \in L^2(0, T; \mathbb{k})$, and $0 < \varepsilon < 2\alpha$, then
$t \mapsto \langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} \in H_{2\alpha - \varepsilon}(0, T;
\mathbb{k})$. -/
theorem memRLSobolev_inner_fractionalEvolutionSol_of_inner_eq_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T ε : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 = 0)
    {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hε0 : 0 < ε) (hε2α : ε < 2 * α) :
    MemRLSobolev (2 * α - ε) T
      (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜) := by
  have h1_ae := inner_fractionalEvolutionSol_eq_add_remOrderOne_ae A hA hpos hinv hα hα2 hT
    f (ψ : X) hp
  have hrem := memRLSobolev_remOrderOne A hA hpos hinv hα hα2
    (by linarith : 0 < 2 * α - ε) (by linarith : 2 * α - ε < 2 * α) hT p f ψ hp
  refine hrem.congr_ae ?_
  filter_upwards [h1_ae] with t ht
  rw [ht, hfψ, zero_mul, zero_add]

/-- Joint intended-domain non-vacuity witness on `LinearPMap.harmonicMulOp` for orthogonal
smoothing with $\alpha = 1$, $T = 1$, $\varepsilon = 1 / 2$ ($0 < \varepsilon < 2\alpha$),
$f = e_0 - e_1$, $\psi = e_0 + e_1$, and $p \equiv 1$. -/
theorem harmonicMulOp_memRLSobolev_inner_orth_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    let e₁ : X := lp.single 2 1 (1 : ℝ)
    let f : X := e₀ - e₁
    let ψ_vec : X := e₀ + e₁
    let p : ℝ → ℝ := fun _ ↦ 1
    ∃ hψ : ψ_vec ∈ LinearPMap.harmonicMulOp.domain,
      ⟪ψ_vec, f⟫_ℝ = 0 ∧ MemLp p 2 (volume.restrict (Ioo 0 1)) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 * (1 : ℝ) ∧
      MemRLSobolev (2 * (1 : ℝ) - 1 / 2) 1 (fun t ↦
        ⟪(⟨ψ_vec, hψ⟩ : LinearPMap.harmonicMulOp.domain).1,
          fractionalEvolutionSol LinearPMap.harmonicMulOp
            LinearPMap.isSelfAdjoint_harmonicMulOp
            LinearPMap.isPositiveDefinite_harmonicMulOp
            LinearPMap.hasCompactInverse_harmonicMulOp 1 f p t⟫_ℝ) := by
  have hψ : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 + lp.single 2 1 1 ∈
      LinearPMap.harmonicMulOp.domain :=
    LinearPMap.harmonicMulOp.domain.add_mem (harmonicMulOp_single_mem_domain 0)
      (harmonicMulOp_single_mem_domain 1)
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hp_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 1)) := memLp_const 1
  exact ⟨hψ, harmonicMulOp_single_add_sub_orth, hp_mem, by norm_num, by norm_num,
    memRLSobolev_inner_fractionalEvolutionSol_of_inner_eq_zero LinearPMap.harmonicMulOp
      LinearPMap.isSelfAdjoint_harmonicMulOp LinearPMap.isPositiveDefinite_harmonicMulOp
      LinearPMap.hasCompactInverse_harmonicMulOp zero_lt_one one_lt_two zero_le_one
      _ ⟨_, hψ⟩ harmonicMulOp_single_add_sub_orth hp_mem (by norm_num) (by norm_num)⟩

end OrthogonalSmoothing

end Papers.arxiv_2606_31113
