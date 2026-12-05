module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.Extinction

/-!
# Lyapunov-Based Sufficient Conditions for Fixed-Time ISS

This module proves the three core Lyapunov sufficiency results for discrete-time fixed-time
input-to-state stability (FxT-ISS):

1. Implication-form to additive-dissipation conversion for continuous dynamics and compact
   target sets (`isFxTISSLyapunov_of_implication_compact`).
2. Implication-form plus subthreshold growth conversion for general (possibly discontinuous)
   dynamics and arbitrary target sets (`isFxTISSLyapunov_of_implication_subthreshold`).
3. Sufficiency of an extinction-based FxT-ISS Lyapunov function for the FxT-ISS property
   (`isFxTISS_of_isFxTISSLyapunov`).

## Main declarations

- `isFxTISSLyapunov_of_implication_compact`: implication-form FxT-ISS Lyapunov criterion under
  joint continuity of `g` and compactness of `A`.
- `isFxTISSLyapunov_of_implication_subthreshold`: implication-form plus subthreshold growth
  criterion without continuity of `g` or compactness of `A`.
- `isFxTISS_of_isFxTISSLyapunov`: existence of an extinction-based FxT-ISS Lyapunov function
  implies fixed-time input-to-state stability of `A`.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section III.A, Proposition 1 and Section V.B:
  `isFxTISSLyapunov_of_implication_compact`.
- Section III.A, Proposition 2 and Section V.D:
  `isFxTISSLyapunov_of_implication_subthreshold`.
- Section III.A, Theorem 1 and Section V.E:
  `isFxTISS_of_isFxTISSLyapunov`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_00657

/-! ## Implication-Form Criteria for Extinction-Based FxT-ISS Lyapunov Functions -/

/-- Under joint continuity of the dynamics `g` and compactness of the nonempty target set `A`,
a continuous nonnegative function `V` sandwiched by class-$\mathcal{K}_\infty$ bounds of $|x|_A$
and satisfying the implication-form extinction inequality
$V(x) \ge \phi(\|u\|) \implies V(g(x, u)) - V(x) \le -\min\{\psi(V(x)), V(x)\}$
is an extinction-based FxT-ISS Lyapunov function. -/
theorem isFxTISSLyapunov_of_implication_compact
    {X U : Type*} [MetricSpace X] [ProperSpace X]
    [SeminormedAddCommGroup U] [ProperSpace U]
    {g : X → U → X} {A : Set X} {V : X → ℝ}
    (hg : Continuous (Function.uncurry g))
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {M : ℕ} {α₁ α₂ φ ψ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hbounds : ∀ x, α₁ (infDist x A) ≤ V x ∧ V x ≤ α₂ (infDist x A))
    (hφ : ODE.IsClassKInf φ) (hψ : MemFxTExtinction M ψ)
    (himp : ∀ x u, φ ‖u‖ ≤ V x → V (g x u) - V x ≤ -min (ψ (V x)) (V x)) :
    IsFxTISSLyapunov g A V := by
  have hψ0 : ψ 0 = 0 := (memFxTExtinction_iff.mp hψ).2.1.2.1
  let Ω : ℝ → Set X := fun r ↦ {x : X | V x ≤ φ r}
  let K : ℝ → Set (X × U) := fun r ↦ Ω r ×ˢ closedBall (0 : U) r
  let F : X × U → ℝ := fun p ↦ V (g p.1 p.2)
  have hF_cont : Continuous F := hV_cont.comp hg
  have hF_nonneg : ∀ p : X × U, 0 ≤ F p := fun p ↦ hV_nonneg (g p.1 p.2)
  have hF_zero : ∀ x u, V x = 0 → ‖u‖ = 0 → V (g x u) = 0 := fun x u hVx hu ↦ by
    have hprem : φ ‖u‖ ≤ V x := by rw [hu, hφ.isClassK.map_zero, hVx]
    have hle := himp x u hprem
    rw [hVx, hψ0, min_self] at hle
    linarith [hV_nonneg (g x u)]
  have hΩ_comp : ∀ {r : ℝ}, 0 ≤ r → IsCompact (Ω r) := fun {r} hr ↦ by
    have hproper := Dynamics.isProperIndicatorOn_infDist_univ hA_comp hA_ne
    have hsub_comp : IsCompact {x ∈ Set.univ | infDist x A ≤ Dynamics.invClassKInf α₁ hα₁ (φ r)} :=
      hproper.isCompact_sublevel _
    have hΩ_closed : IsClosed (Ω r) := isClosed_le hV_cont continuous_const
    refine hsub_comp.of_isClosed_subset hΩ_closed fun x hx ↦ ⟨trivial, ?_⟩
    exact Dynamics.le_invClassKInf_of_le hα₁ infDist_nonneg (hφ.isClassK.nonneg hr)
      ((hbounds x).1.trans hx)
  have hΩ_ne : ∀ {r : ℝ}, 0 ≤ r → (Ω r).Nonempty := fun {r} hr ↦ by
    obtain ⟨a, ha⟩ := hA_ne
    refine ⟨a, ?_⟩
    have hVa : V a ≤ 0 := by
      have := (hbounds a).2
      rwa [Metric.infDist_zero_of_mem ha, hα₂.isClassK.map_zero] at this
    exact hVa.trans (hφ.isClassK.nonneg hr)
  have hK_comp : ∀ {r : ℝ}, 0 ≤ r → IsCompact (K r) := fun {r} hr ↦
    (hΩ_comp hr).prod (isCompact_closedBall (0 : U) r)
  have hK_ne : ∀ {r : ℝ}, 0 ≤ r → (K r).Nonempty := fun {r} hr ↦
    (hΩ_ne hr).prod ⟨0, Metric.mem_closedBall_self hr⟩
  have hK_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≤ r₂ → K r₁ ⊆ K r₂ :=
    fun hr₁ hr₂ hle ↦ Set.prod_mono
      (fun x hx ↦ le_trans hx (hφ.isClassK.monotoneOn hr₁ hr₂ hle))
      (Metric.closedBall_subset_closedBall hle)
  let q : ℝ → ℝ := fun r ↦ if 0 ≤ r then sSup (F '' K r) else 0
  have hq_bdd : ∀ {r : ℝ}, 0 ≤ r → BddAbove (F '' K r) := fun hr ↦
    ((hK_comp hr).image hF_cont).bddAbove
  have hq_attained : ∀ {r : ℝ}, 0 ≤ r → ∃ p ∈ K r, F p = q r := fun {r} hr ↦ by
    obtain ⟨p, hpK, hpmax⟩ := (hK_comp hr).exists_isMaxOn (hK_ne hr) hF_cont.continuousOn
    refine ⟨p, hpK, ?_⟩
    rw [show q r = sSup (F '' K r) by simp [q, hr]]
    refine le_antisymm (le_csSup (hq_bdd hr) ⟨p, hpK, rfl⟩) (csSup_le ((hK_ne hr).image F) ?_)
    rintro _ ⟨p', hp', rfl⟩
    exact hpmax hp'
  have hq_nonneg : ∀ r, 0 ≤ r → 0 ≤ q r := fun r hr ↦ by
    obtain ⟨p, _, hpF⟩ := hq_attained hr
    rw [← hpF]
    exact hF_nonneg p
  have hq_le : ∀ {r : ℝ} {p : X × U}, 0 ≤ r → p ∈ K r → F p ≤ q r := fun {r} {p} hr hp ↦ by
    rw [show q r = sSup (F '' K r) by simp [q, hr]]
    exact le_csSup (hq_bdd hr) ⟨p, hp, rfl⟩
  have hq_mono : MonotoneOn q (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rw [show q r₁ = sSup (F '' K r₁) by simp [q, mem_Ici.mp hr₁],
      show q r₂ = sSup (F '' K r₂) by simp [q, mem_Ici.mp hr₂]]
    exact csSup_le_csSup (hq_bdd hr₂) ((hK_ne hr₁).image F)
      (image_mono (hK_mono hr₁ hr₂ hle))
  have hq_zero : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex : ∀ n : ℕ, ∃ r : ℝ, ∃ p : X × U,
        0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧ p ∈ K r ∧ ε ≤ F p := fun n ↦ by
      have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨r, hr_mem, hr_dist, hq_ge⟩ := hbad (1 / ((n : ℝ) + 1)) hδ
      have hr_pos : 0 < r := mem_Ioi.mp hr_mem
      have hr_lt : r < 1 / ((n : ℝ) + 1) := by
        rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
      have hq_ge' : ε ≤ q r := by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nonneg r hr_pos.le)] at hq_ge
      obtain ⟨p, hpK, hpF⟩ := hq_attained hr_pos.le
      exact ⟨r, p, hr_pos, hr_lt, hpK, hpF ▸ hq_ge'⟩
    choose r p hr_pos hr_lt hpK hFp using hex
    have hr_le_one : ∀ n : ℕ, r n ≤ 1 := fun n ↦ by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
      exact (hr_lt n).le.trans h1
    have hpK1 : ∀ n : ℕ, p n ∈ K 1 := fun n ↦
      hK_mono (hr_pos n).le zero_le_one (hr_le_one n) (hpK n)
    obtain ⟨pstar, _, σ, hσ_mono, hσ_lim⟩ := (hK_comp zero_le_one).tendsto_subseq hpK1
    have hrσ_lim : Tendsto (r ∘ σ) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hr_pos (σ k)).le) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hk_le : (k : ℝ) + 1 ≤ (σ k : ℝ) + 1 := by
        have := hσ_mono.id_le k
        exact_mod_cast Nat.add_le_add_right this 1
      have hdiv : 1 / ((σ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk_le
      exact (hr_lt (σ k)).le.trans hdiv
    have hrσ_within : Tendsto (r ∘ σ) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrσ_lim
        (Filter.Eventually.of_forall fun k ↦ (hr_pos (σ k)).le)
    have hφσ_lim : Tendsto (fun k ↦ φ (r (σ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hφ.isClassK.map_zero] using
        (hφ.isClassK.continuousOn 0 le_rfl).tendsto.comp hrσ_within
    have hV_lim : Tendsto (fun k ↦ V (p (σ k)).1) atTop (𝓝 (V pstar.1)) :=
      (hV_cont.comp continuous_fst).continuousAt.tendsto.comp hσ_lim
    have hV_eq : V pstar.1 = 0 := le_antisymm
      (le_of_tendsto_of_tendsto hV_lim hφσ_lim
        (Filter.Eventually.of_forall fun k ↦ (hpK (σ k)).1))
      (hV_nonneg pstar.1)
    have hu_lim : Tendsto (fun k ↦ ‖(p (σ k)).2‖) atTop (𝓝 ‖pstar.2‖) :=
      (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hσ_lim
    have hu_eq : ‖pstar.2‖ = 0 := le_antisymm
      (le_of_tendsto_of_tendsto hu_lim hrσ_lim
        (Filter.Eventually.of_forall fun k ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hpK (σ k)).2))
      (norm_nonneg _)
    have hF_star : F pstar = 0 := hF_zero pstar.1 pstar.2 hV_eq hu_eq
    have hF_lim : Tendsto (fun k ↦ F (p (σ k))) atTop (𝓝 (F pstar)) :=
      hF_cont.continuousAt.tendsto.comp hσ_lim
    have hε_le : ε ≤ F pstar := ge_of_tendsto' hF_lim fun k ↦ hFp (σ k)
    linarith
  obtain ⟨qbar, hqbar, hq_le_qbar⟩ := exists_isClassKInf_ge hq_nonneg hq_mono hq_zero
  refine isFxTISSLyapunov_iff.mpr
    ⟨hV_cont, hV_nonneg, M, α₁, α₂, qbar, ψ, hα₁, hα₂, hqbar, hψ, hbounds, fun x u ↦ ?_⟩
  rcases le_total (φ ‖u‖) (V x) with hcase | hcase
  · have h1 := himp x u hcase
    have h2 : 0 ≤ qbar ‖u‖ := hqbar.isClassK.nonneg (norm_nonneg u)
    linarith
  · have hpK : (x, u) ∈ K ‖u‖ :=
      ⟨hcase, by simp [Metric.mem_closedBall, dist_zero_right]⟩
    have h1 : V (g x u) ≤ qbar ‖u‖ :=
      (hq_le (norm_nonneg u) hpK).trans (hq_le_qbar ‖u‖ (norm_nonneg u))
    have h2 : min (ψ (V x)) (V x) ≤ V x := min_le_right _ _
    linarith

/-- Implication-form plus subthreshold-growth criterion for extinction-based FxT-ISS Lyapunov
functions, valid without continuity of `g` or compactness of `A`. -/
theorem isFxTISSLyapunov_of_implication_subthreshold
    {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    {g : X → U → X} {A : Set X} {V : X → ℝ}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {M : ℕ} {α₁ α₂ φ κ ψ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hbounds : ∀ x, α₁ (infDist x A) ≤ V x ∧ V x ≤ α₂ (infDist x A))
    (hκ : ODE.IsClassKInf κ) (hψ : MemFxTExtinction M ψ)
    (himp : ∀ x u, φ ‖u‖ ≤ V x → V (g x u) - V x ≤ -min (ψ (V x)) (V x))
    (hsub : ∀ x u, V x ≤ φ ‖u‖ → V (g x u) ≤ κ ‖u‖) :
    IsFxTISSLyapunov g A V := by
  refine isFxTISSLyapunov_iff.mpr
    ⟨hV_cont, hV_nonneg, M, α₁, α₂, κ, ψ, hα₁, hα₂, hκ, hψ, hbounds, fun x u ↦ ?_⟩
  rcases le_total (φ ‖u‖) (V x) with hcase | hcase
  · have h1 := himp x u hcase
    have h2 : 0 ≤ κ ‖u‖ := hκ.isClassK.nonneg (norm_nonneg u)
    linarith
  · have h1 := hsub x u hcase
    have h2 : min (ψ (V x)) (V x) ≤ V x := min_le_right _ _
    linarith

/-! ## Sufficiency of Extinction-Based FxT-ISS Lyapunov Functions -/

private lemma continuousOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {D : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ f i x)) D := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hfa : ContinuousOn (f a) D := hf a (Finset.mem_cons_self a t)
    have hft : ContinuousOn (fun x ↦ t.sup' ht (fun i ↦ f i x)) D :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hsup : (fun x ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ f a x ⊔ t.sup' ht (fun i ↦ f i x) := by
      ext x
      exact Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hsup]
    exact hfa.sup hft

private lemma tendsto_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 c)) :
    Tendsto (fun x ↦ s.sup' hs (fun i ↦ f i x)) l (𝓝 c) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hfa : Tendsto (f a) l (𝓝 c) := hf a (Finset.mem_cons_self a t)
    have hft : Tendsto (fun x ↦ t.sup' ht (fun i ↦ f i x)) l (𝓝 c) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hsup : (fun x ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ f a x ⊔ t.sup' ht (fun i ↦ f i x) := by
      ext x
      exact Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hsup]
    simpa only [sup_idem] using hfa.max hft

private lemma tendsto_atTop_sSup_of_monotoneOn {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) {H : ℝ} (hH : ∀ s, 0 ≤ s → h s ≤ H) :
    Tendsto h atTop (𝓝 (sSup (h '' Ici 0))) := by
  have hne : (h '' Ici 0).Nonempty := ⟨h 0, 0, le_rfl, rfl⟩
  have hbdd : BddAbove (h '' Ici 0) := ⟨H, by rintro _ ⟨s, hs, rfl⟩; exact hH s hs⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup (h '' Ici 0)) hε)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := hs₀.trans hs
  have h1 : h s₀ ≤ h s := hh_mono hs₀ hs0 hs
  have h2 : h s ≤ sSup (h '' Ici 0) := le_csSup hbdd ⟨s, hs0, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma iterate_shifted_tendsto {h ρ : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ s, 0 ≤ h s)
    (hρ_nonneg : ∀ r, 0 ≤ r → 0 ≤ ρ r) (hρ_zero : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    ∀ (k : ℕ) {y : ℝ → ℝ} {y₀ : ℝ}, 0 ≤ y₀ → (∀ r, 0 < r → 0 ≤ y r) →
      Tendsto y (𝓝[>] 0) (𝓝 y₀) →
      Tendsto (fun r ↦ (fun s ↦ h s + ρ r)^[k] (y r)) (𝓝[>] 0) (𝓝 (h^[k] y₀)) := by
  intro k
  induction k with
  | zero =>
    intro y y₀ _ _ hy_lim
    simpa using hy_lim
  | succ k ih =>
    intro y y₀ hy₀ hy_nonneg hy_lim
    have hiter_nonneg : ∀ (m : ℕ) {r s : ℝ}, 0 ≤ r → 0 ≤ s →
        0 ≤ (fun t ↦ h t + ρ r)^[m] s := by
      intro m
      induction m with
      | zero => intro _ _ _ hs; simpa using hs
      | succ m _ =>
        intro r _ hr _
        rw [Function.iterate_succ_apply']
        exact add_nonneg (hh_nonneg _) (hρ_nonneg r hr)
    have hh_iter_nonneg : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → 0 ≤ h^[m] s := by
      intro m
      induction m with
      | zero => intro _ hs; simpa using hs
      | succ m _ => intro s _; rw [Function.iterate_succ_apply']; exact hh_nonneg _
    have hk_lim := ih hy₀ hy_nonneg hy_lim
    have hk_within : Tendsto (fun r ↦ (fun s ↦ h s + ρ r)^[k] (y r))
        (𝓝[>] 0) (𝓝[Ici 0] (h^[k] y₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim
        (eventually_nhdsWithin_of_forall fun r hr ↦
          hiter_nonneg k (mem_Ioi.mp hr).le (hy_nonneg r (mem_Ioi.mp hr)))
    have hh_lim : Tendsto (fun r ↦ h ((fun s ↦ h s + ρ r)^[k] (y r)))
        (𝓝[>] 0) (𝓝 (h (h^[k] y₀))) :=
      (hh_cont (h^[k] y₀) (hh_iter_nonneg k hy₀)).tendsto.comp hk_within
    have hsum := hh_lim.add hρ_zero
    simpa only [Function.iterate_succ_apply', add_zero] using hsum

/-- Existence of an extinction-based FxT-ISS Lyapunov function implies fixed-time
input-to-state stability of the target set `A`. -/
theorem isFxTISS_of_isFxTISSLyapunov
    {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    {g : X → U → X} {A : Set X} {V : X → ℝ}
    (hV : IsFxTISSLyapunov g A V) :
    IsFxTISS g A := by
  obtain ⟨_, hV_nonneg, M, α₁, α₂, ρ, ψ, hα₁, hα₂, hρ, hψ, hbounds, hdiss⟩ :=
    isFxTISSLyapunov_iff.mp hV
  obtain ⟨hM, hpd, hext⟩ := memFxTExtinction_iff.mp hψ
  obtain ⟨H, hH_pos, hH_le, _⟩ := hψ.exists_envelope_upperBound
  let h : ℝ → ℝ := monotoneEnvelope ψ
  have hh_cont : ContinuousOn h (Ici 0) := monotoneEnvelope_continuousOn hpd.1
  have hh_mono : MonotoneOn h (Ici 0) := monotoneEnvelope_monotoneOn hpd.1
  have hh_nonneg : ∀ s, 0 ≤ h s := monotoneEnvelope_nonneg hpd.1
  have hh_iter_nonneg : ∀ k {s : ℝ}, 0 ≤ s → 0 ≤ h^[k] s :=
    fun k _ hs ↦ iterate_monotoneEnvelope_nonneg hpd.1 k hs
  have hh_iter_zero : ∀ k, h^[k] 0 = 0 := iterate_monotoneEnvelope_zero hpd.2.1
  have hh_iter_mono : ∀ k, MonotoneOn h^[k] (Ici 0) :=
    iterate_monotoneEnvelope_monotoneOn hpd.1
  have hh_iter_cont : ∀ k, ContinuousOn h^[k] (Ici 0) :=
    iterate_monotoneEnvelope_continuousOn hpd.1
  have hρ_zero : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hρ.isClassK.map_zero] using
      (hρ.isClassK.continuousOn 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  -- One-step inequality and shifted comparison operator `T r s = h s + ρ r`.
  have hone_step : ∀ x u, V (g x u) ≤ h (V x) + ρ ‖u‖ := fun x u ↦ by
    have h1 := hdiss x u
    have h2 : V x - min (ψ (V x)) (V x) = posPartGap ψ (V x) := by
      rw [sub_min_eq_posPart, posPartGap_apply]
    have h3 : posPartGap ψ (V x) ≤ h (V x) :=
      posPartGap_le_monotoneEnvelope hpd.1 (hV_nonneg x) le_rfl
    linarith
  let T : ℝ → ℝ → ℝ := fun r s ↦ h s + ρ r
  have hT_nonneg : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ T r s := fun hr ↦
    add_nonneg (hh_nonneg _) (hρ.isClassK.nonneg hr)
  have hT_mono_s : ∀ {r : ℝ}, MonotoneOn (T r) (Ici 0) := fun {_} a ha b hb hab ↦
    add_le_add_left (hh_mono ha hb hab) _
  have hT_mono_r : ∀ {r₁ r₂ s : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≤ r₂ → T r₁ s ≤ T r₂ s :=
    fun hr₁ hr₂ hle ↦ add_le_add_right (hρ.isClassK.monotoneOn hr₁ hr₂ hle) _
  have hT_iter_nonneg : ∀ (m : ℕ) {r s : ℝ}, 0 ≤ r → 0 ≤ s → 0 ≤ (T r)^[m] s := by
    intro m
    induction m with
    | zero => intro _ _ _ hs; simpa using hs
    | succ m _ =>
      intro r s hr _
      rw [Function.iterate_succ_apply']
      exact hT_nonneg hr
  have hT_iter_mono_s : ∀ (m : ℕ) {r : ℝ}, 0 ≤ r → MonotoneOn (T r)^[m] (Ici 0) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ hab; exact hab
    | succ m ih =>
      intro r hr a ha b hb hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT_mono_s (hT_iter_nonneg m hr ha) (hT_iter_nonneg m hr hb) (ih hr ha hb hab)
  have hT_iter_mono_r : ∀ (m : ℕ) {r₁ r₂ s : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≤ r₂ → 0 ≤ s →
      (T r₁)^[m] s ≤ (T r₂)^[m] s := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _; exact le_rfl
    | succ m ih =>
      intro r₁ r₂ s hr₁ hr₂ hr hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hT_mono_s (hT_iter_nonneg m hr₁ hs) (hT_iter_nonneg m hr₂ hs)
        (ih hr₁ hr₂ hr hs)).trans (hT_mono_r hr₁ hr₂ hr)
  have hT_iter_ge_h : ∀ (m : ℕ) {r s : ℝ}, 0 ≤ r → 0 ≤ s → h^[m] s ≤ (T r)^[m] s := by
    intro m
    induction m with
    | zero => intro _ _ _ _; exact le_rfl
    | succ m ih =>
      intro r s hr hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : h (h^[m] s) ≤ h ((T r)^[m] s) :=
        hh_mono (hh_iter_nonneg m hs) (hT_iter_nonneg m hr hs) (ih hr hs)
      have h2 : 0 ≤ ρ r := hρ.isClassK.nonneg hr
      dsimp [T]
      linarith
  have hh_iter_succ_le_H : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → h^[m + 1] s ≤ H := fun m {_} hs ↦ by
    rw [Function.iterate_succ_apply']
    exact hH_le _ (hh_iter_nonneg m hs)
  have hT_iter_succ_le_H : ∀ (m : ℕ) {r s : ℝ}, 0 ≤ r → 0 ≤ s → (T r)^[m + 1] s ≤ H + ρ r :=
    fun m {_ _} hr hs ↦ by
      rw [Function.iterate_succ_apply']
      exact add_le_add_left (hH_le _ (hT_iter_nonneg m hr hs)) _
  -- Trajectory comparison along finite input windows.
  have htraj_le : ∀ (x₀ : X) (u : ℕ → U) (k m : ℕ) (r : ℝ), 0 ≤ r →
      (∀ i < m, ‖u (k + i)‖ ≤ r) →
      V (discreteTraj g x₀ u (k + m)) ≤ (T r)^[m] (V (discreteTraj g x₀ u k)) := by
    intro x₀ u k m r hr
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hu
      have hstep := hone_step (discreteTraj g x₀ u (k + m)) (u (k + m))
      have hm_le := ih fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)
      have hh_le : h (V (discreteTraj g x₀ u (k + m))) ≤
          h ((T r)^[m] (V (discreteTraj g x₀ u k))) :=
        hh_mono (hV_nonneg _) (hT_iter_nonneg m hr (hV_nonneg _)) hm_le
      have hρ_le : ρ ‖u (k + m)‖ ≤ ρ r :=
        hρ.isClassK.monotoneOn (norm_nonneg _) hr (hu m (Nat.lt_succ_self m))
      have hidx : k + (m + 1) = (k + m) + 1 := by omega
      rw [hidx, discreteTraj_succ, Function.iterate_succ_apply']
      dsimp [T]
      linarith
  -- Step 1: Uniform asymptotic bound `Γbar` after horizon `M`.
  let Hstar : ℝ := sSup (h '' Ici 0)
  have hH_bdd : BddAbove (h '' Ici 0) := ⟨H, by rintro _ ⟨s, hs, rfl⟩; exact hH_le s hs⟩
  have hHstar_ge : ∀ s, 0 ≤ s → h s ≤ Hstar := fun s hs ↦ le_csSup hH_bdd ⟨s, hs, rfl⟩
  have hHstar_nonneg : 0 ≤ Hstar := (hh_nonneg 0).trans (hHstar_ge 0 le_rfl)
  have hh_lim_Hstar : Tendsto h atTop (𝓝 Hstar) := tendsto_atTop_sSup_of_monotoneOn hh_mono hH_le
  have hHstar_ext : h^[M - 1] Hstar = 0 := by
    have hh_within : Tendsto h atTop (𝓝[Ici 0] Hstar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim_Hstar
        (Filter.Eventually.of_forall hh_nonneg)
    have hlim1 : Tendsto (fun s ↦ h^[M - 1] (h s)) atTop (𝓝 (h^[M - 1] Hstar)) :=
      (hh_iter_cont (M - 1) Hstar hHstar_nonneg).tendsto.comp hh_within
    have hlim2 : Tendsto (fun s ↦ h^[M - 1] (h s)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hcomp : h^[M - 1] (h s) = h^[M] s := by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
      rw [hcomp, hext s hs]
    exact tendsto_nhds_unique hlim1 hlim2
  let Γ : ℝ → ℝ := fun r ↦ (T r)^[M - 1] (Hstar + ρ r)
  have hΓ_nonneg : ∀ r, 0 ≤ r → 0 ≤ Γ r := fun r hr ↦
    hT_iter_nonneg (M - 1) hr (add_nonneg hHstar_nonneg (hρ.isClassK.nonneg hr))
  have hΓ_mono : MonotoneOn Γ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have h1 : Hstar + ρ r₁ ≤ Hstar + ρ r₂ :=
      add_le_add_right (hρ.isClassK.monotoneOn hr₁ hr₂ hle) _
    have h1_nonneg : 0 ≤ Hstar + ρ r₁ := add_nonneg hHstar_nonneg (hρ.isClassK.nonneg hr₁)
    have h2_nonneg : 0 ≤ Hstar + ρ r₂ := add_nonneg hHstar_nonneg (hρ.isClassK.nonneg hr₂)
    exact (hT_iter_mono_r (M - 1) hr₁ hr₂ hle h1_nonneg).trans
      (hT_iter_mono_s (M - 1) hr₂ h1_nonneg h2_nonneg h1)
  have hΓ_dom : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → (T r)^[M] s ≤ Γ r := fun {r s} hr hs ↦ by
    have hsplit : (T r)^[M] s = (T r)^[M - 1] (T r s) := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
    rw [hsplit]
    exact hT_iter_mono_s (M - 1) hr (hT_nonneg hr)
      (add_nonneg hHstar_nonneg (hρ.isClassK.nonneg hr))
      (add_le_add_left (hHstar_ge s hs) _)
  have hΓ_zero : Tendsto Γ (𝓝[>] 0) (𝓝 0) := by
    have hy_lim : Tendsto (fun r ↦ Hstar + ρ r) (𝓝[>] 0) (𝓝 Hstar) := by
      simpa only [add_zero] using tendsto_const_nhds.add hρ_zero
    have hlim := iterate_shifted_tendsto hh_cont hh_nonneg
      (fun r hr ↦ hρ.isClassK.nonneg hr) hρ_zero (M - 1) hHstar_nonneg
      (fun r hr ↦ add_nonneg hHstar_nonneg (hρ.isClassK.nonneg hr.le)) hy_lim
    rwa [hHstar_ext] at hlim
  obtain ⟨Γbar, hΓbar, hΓ_le_Γbar⟩ := exists_isClassKInf_ge hΓ_nonneg hΓ_mono hΓ_zero
  -- Step 2: Uniform finite-horizon perturbation bounds `d j r`.
  let d : ℕ → ℝ → ℝ := fun j r ↦
    if 0 ≤ r then sSup ((fun s ↦ (T r)^[j] s - h^[j] s) '' Ici 0) else 0
  have hd_bdd : ∀ (j : ℕ) {r : ℝ}, 0 ≤ r →
      BddAbove ((fun s ↦ (T r)^[j] s - h^[j] s) '' Ici 0) := fun j {r} hr ↦ by
    cases j with
    | zero =>
      refine ⟨0, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      simp
    | succ m =>
      refine ⟨H + ρ r, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      linarith [hT_iter_succ_le_H m hr hs, hh_iter_nonneg (m + 1) hs]
  have hd_le : ∀ (j : ℕ) {r s : ℝ}, 0 ≤ r → 0 ≤ s → (T r)^[j] s - h^[j] s ≤ d j r :=
    fun j {r s} hr hs ↦ by
      rw [show d j r = sSup ((fun t ↦ (T r)^[j] t - h^[j] t) '' Ici 0) by simp [d, hr]]
      exact le_csSup (hd_bdd j hr) ⟨s, hs, rfl⟩
  have hd_nonneg : ∀ (j : ℕ) (r : ℝ), 0 ≤ r → 0 ≤ d j r := fun j r hr ↦
    (sub_nonneg.mpr (hT_iter_ge_h j hr le_rfl)).trans (hd_le j hr le_rfl)
  have hd_mono : ∀ (j : ℕ), MonotoneOn (d j) (Ici 0) := fun j r₁ hr₁ r₂ hr₂ hle ↦ by
    rw [show d j r₁ = sSup ((fun t ↦ (T r₁)^[j] t - h^[j] t) '' Ici 0) by
      simp [d, mem_Ici.mp hr₁]]
    refine csSup_le ⟨(T r₁)^[j] 0 - h^[j] 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (sub_le_sub_right (hT_iter_mono_r j hr₁ hr₂ hle hs) _).trans (hd_le j hr₂ hs)
  have hd_zero : ∀ j : ℕ, Tendsto (d j) (𝓝[>] 0) (𝓝 0) := by
    intro j
    induction j with
    | zero =>
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
      symm
      refine le_antisymm ?_ (hd_nonneg 0 r hr0)
      rw [show d 0 r = sSup ((fun t ↦ (T r)^[0] t - h^[0] t) '' Ici 0) by simp [d, hr0]]
      refine csSup_le ⟨(T r)^[0] 0 - h^[0] 0, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨s, _, rfl⟩
      simp
    | succ j ih =>
      cases j with
      | zero =>
        refine hρ_zero.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
        have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
        have hdiff : ∀ s, (T r)^[1] s - h^[1] s = ρ r := fun s ↦ by
          simp [T]
        have h1 : ρ r ≤ d 1 r := by
          have := hd_le 1 hr0 le_rfl
          rwa [hdiff 0] at this
        have h2 : d 1 r ≤ ρ r := by
          rw [show d 1 r = sSup ((fun t ↦ (T r)^[1] t - h^[1] t) '' Ici 0) by simp [d, hr0]]
          refine csSup_le ⟨(T r)^[1] 0 - h^[1] 0, 0, le_rfl, rfl⟩ ?_
          rintro _ ⟨s, _, rfl⟩
          exact (hdiff s).le
        exact le_antisymm h1 h2
      | succ m =>
        let B : ℝ := H + ρ 1
        have huc := isCompact_Icc.uniformContinuousOn_of_continuous
          (hh_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) B ⊆ Ici 0))
        rw [Metric.uniformContinuousOn_iff] at huc
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 4) (by linarith)
        obtain ⟨δ₁, hδ₁, hρ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hρ_zero (ε / 4) (by linarith)
        obtain ⟨δ₂, hδ₂, hd_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp ih δ hδ
        refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun r hr_mem hr_dist ↦ ?_⟩
        have hr_pos : 0 < r := mem_Ioi.mp hr_mem
        have hr_lt_one : r < 1 := by
          have := lt_of_lt_of_le hr_dist (min_le_left _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at this
        have hr_dist₁ : dist r 0 < δ₁ :=
          lt_of_lt_of_le hr_dist ((min_le_right _ _).trans (min_le_left _ _))
        have hr_dist₂ : dist r 0 < δ₂ :=
          lt_of_lt_of_le hr_dist ((min_le_right _ _).trans (min_le_right _ _))
        have hρ_lt : ρ r < ε / 4 := by
          have := hρ_ball hr_mem hr_dist₁
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.isClassK.nonneg hr_pos.le)] at this
        have hd_lt : d (m + 1) r < δ := by
          have := hd_ball hr_mem hr_dist₂
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg (m + 1) r hr_pos.le)] at this
        have hρ_le_one : ρ r ≤ ρ 1 :=
          hρ.isClassK.monotoneOn hr_pos.le zero_le_one hr_lt_one.le
        have hd_succ_le : d (m + 2) r ≤ ε / 2 := by
          rw [show d (m + 2) r = sSup ((fun t ↦ (T r)^[m + 2] t - h^[m + 2] t) '' Ici 0) by
            simp [d, hr_pos.le]]
          refine csSup_le ⟨(T r)^[m + 2] 0 - h^[m + 2] 0, 0, le_rfl, rfl⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          have hx_mem : (T r)^[m + 1] s ∈ Icc 0 B :=
            ⟨hT_iter_nonneg (m + 1) hr_pos.le hs,
              (hT_iter_succ_le_H m hr_pos.le hs).trans (add_le_add_right hρ_le_one H)⟩
          have hy_mem : h^[m + 1] s ∈ Icc 0 B :=
            ⟨hh_iter_nonneg (m + 1) hs,
              (hh_iter_succ_le_H m hs).trans (by linarith [hρ.isClassK.nonneg zero_le_one])⟩
          have hxy_nonneg : 0 ≤ (T r)^[m + 1] s - h^[m + 1] s :=
            sub_nonneg.mpr (hT_iter_ge_h (m + 1) hr_pos.le hs)
          have hxy_dist : dist ((T r)^[m + 1] s) (h^[m + 1] s) < δ := by
            rw [Real.dist_eq, abs_of_nonneg hxy_nonneg]
            exact (hd_le (m + 1) hr_pos.le hs).trans_lt hd_lt
          have hh_dist := hδ_uc _ hx_mem _ hy_mem hxy_dist
          rw [Real.dist_eq, abs_lt] at hh_dist
          have hT_step : (T r)^[m + 2] s = h ((T r)^[m + 1] s) + ρ r :=
            Function.iterate_succ_apply' (T r) (m + 1) s
          have hh_step : h^[m + 2] s = h (h^[m + 1] s) :=
            Function.iterate_succ_apply' h (m + 1) s
          dsimp only
          rw [hT_step, hh_step]
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg (m + 2) r hr_pos.le)]
        linarith
  -- Step 3: Aggregate perturbation bound `dbar`, gain `γ`, and transient bound `β`.
  have hrange_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM⟩
  let dmax : ℝ → ℝ := fun r ↦ (Finset.range M).sup' hrange_ne (fun j ↦ d j r)
  have hdmax_nonneg : ∀ r, 0 ≤ r → 0 ≤ dmax r := fun r hr ↦
    (hd_nonneg 0 r hr).trans
      (Finset.le_sup' (f := fun j ↦ d j r) (Finset.mem_range.mpr hM))
  have hdmax_mono : MonotoneOn dmax (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦
    Finset.sup'_le hrange_ne _ fun j hj ↦
      (hd_mono j hr₁ hr₂ hle).trans (Finset.le_sup' (f := fun j ↦ d j r₂) hj)
  have hdmax_zero : Tendsto dmax (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sup' hrange_ne fun j _ ↦ hd_zero j
  obtain ⟨dbar, hdbar, hdmax_le_dbar⟩ :=
    exists_isClassKInf_ge hdmax_nonneg hdmax_mono hdmax_zero
  let γtilde : ℝ → ℝ := fun r ↦ max (2 * dbar r) (Γbar r)
  have hγtilde : ODE.IsClassKInf γtilde :=
    isClassKInf_max (hdbar.const_mul two_pos) hΓbar
  let γ : ℝ → ℝ := fun r ↦ Dynamics.invClassKInf α₁ hα₁ (γtilde r)
  have hγ : ODE.IsClassKInf γ := by
    simpa [Function.comp_def, γ] using (Dynamics.isClassKInf_invClassKInf hα₁).comp hγtilde
  let tailMax : (k : ℕ) → k < M → ℝ → ℝ := fun k hk y ↦
    (Finset.Ico k M).sup' ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩⟩ (fun j ↦ h^[j] y)
  have htail_ge : ∀ (k : ℕ) (hk : k < M) (y : ℝ), h^[k] y ≤ tailMax k hk y :=
    fun k hk y ↦ Finset.le_sup' (f := fun j ↦ h^[j] y) (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)
  have htail_nonneg : ∀ (k : ℕ) (hk : k < M) {y : ℝ}, 0 ≤ y → 0 ≤ tailMax k hk y :=
    fun k hk {_} hy ↦ (hh_iter_nonneg k hy).trans (htail_ge k hk _)
  have htail_zero : ∀ (k : ℕ) (hk : k < M), tailMax k hk 0 = 0 := fun k hk ↦
    le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ (hh_iter_zero j).le)
      (htail_nonneg k hk le_rfl)
  have htail_mono : ∀ (k : ℕ) (hk : k < M), MonotoneOn (tailMax k hk) (Ici 0) :=
    fun k hk a ha b hb hab ↦
      Finset.sup'_le _ _ fun j hj ↦
        (hh_iter_mono j ha hb hab).trans (Finset.le_sup' (f := fun i ↦ h^[i] b) hj)
  have htail_cont : ∀ (k : ℕ) (hk : k < M), ContinuousOn (tailMax k hk) (Ici 0) :=
    fun k hk ↦ continuousOn_finset_sup' ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk⟩⟩
      fun j _ ↦ hh_iter_cont j
  have htail_anti : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < M) (hk₂ : k₂ < M), k₁ ≤ k₂ →
      ∀ y, tailMax k₂ hk₂ y ≤ tailMax k₁ hk₁ y := fun hk₁ hk₂ hle y ↦
    Finset.sup'_mono (fun j ↦ h^[j] y) (Finset.Ico_subset_Ico_left hle) _
  let β : ℝ → ℕ → ℝ := fun s k ↦
    if hk : k < M then
      Dynamics.invClassKInf α₁ hα₁ (2 * (tailMax k hk (α₂ s) + α₂ s))
    else 0
  have hβ_K : ∀ k, k < M → ODE.IsClassK (fun r ↦ β r k) := fun k hk ↦ by
    have hinner : ODE.IsClassK (fun r ↦ 2 * (tailMax k hk (α₂ r) + α₂ r)) := by
      refine ⟨continuousOn_const.mul
        (((htail_cont k hk).comp hα₂.isClassK.continuousOn
          fun _ hr ↦ hα₂.isClassK.nonneg hr).add hα₂.isClassK.continuousOn), ?_, ?_⟩
      · simp [hα₂.isClassK.map_zero, htail_zero k hk]
      · intro a ha b hb hab
        have h1 : α₂ a < α₂ b := hα₂.isClassK.strictMonoOn ha hb hab
        have h2 : tailMax k hk (α₂ a) ≤ tailMax k hk (α₂ b) :=
          htail_mono k hk (hα₂.isClassK.nonneg ha) (hα₂.isClassK.nonneg hb) h1.le
        linarith
    have hcomp := (Dynamics.isClassKInf_invClassKInf hα₁).isClassK.comp hinner
    simpa [Function.comp_def, β, hk] using hcomp
  have hβ_KL : IsClassKLFxT β := by
    refine isClassKLFxT_iff.mpr ⟨M, hM, fun k ↦ ?_, hβ_K, fun r hr k₁ k₂ hle ↦ ?_,
      fun r _ k hk ↦ by simp [β, Nat.not_lt.mpr hk]⟩
    · by_cases hk : k < M
      · exact ⟨(hβ_K k hk).continuousOn, (hβ_K k hk).monotoneOn, (hβ_K k hk).map_zero⟩
      · have hconst : (fun r : ℝ ↦ β r k) = fun _ ↦ 0 := by ext r; simp [β, hk]
        rw [hconst]
        exact ⟨continuousOn_const, monotoneOn_const, by simp [β, hk]⟩
    · by_cases hk₂ : k₂ < M
      · have hk₁ : k₁ < M := lt_of_le_of_lt hle hk₂
        simp only [β, hk₁, hk₂, ↓reduceDIte]
        have harg_nonneg : 0 ≤ 2 * (tailMax k₂ hk₂ (α₂ r) + α₂ r) :=
          mul_nonneg zero_le_two
            (add_nonneg (htail_nonneg k₂ hk₂ (hα₂.isClassK.nonneg hr)) (hα₂.isClassK.nonneg hr))
        have harg_le : 2 * (tailMax k₂ hk₂ (α₂ r) + α₂ r) ≤
            2 * (tailMax k₁ hk₁ (α₂ r) + α₂ r) := by
          linarith [htail_anti hk₁ hk₂ hle (α₂ r)]
        exact (Dynamics.isClassKInf_invClassKInf hα₁).isClassK.monotoneOn
          harg_nonneg (harg_nonneg.trans harg_le) harg_le
      · simp only [β, hk₂, ↓reduceDIte]
        by_cases hk₁ : k₁ < M
        · exact (hβ_K k₁ hk₁).nonneg hr
        · simp [hk₁]
  refine isFxTISS_iff_forall_input.mpr ⟨β, γ, hβ_KL, hγ.isClassK, fun x₀ u j ↦ ?_⟩
  set Uj : ℝ := inputSupNorm u j
  have hUj_nonneg : 0 ≤ Uj := inputSupNorm_nonneg u j
  by_cases hj : j < M
  · have htraj : V (discreteTraj g x₀ u j) ≤ (T Uj)^[j] (V x₀) := by
      simpa [discreteTraj_zero] using htraj_le x₀ u 0 j Uj hUj_nonneg fun i hi ↦ by
        simpa using norm_le_inputSupNorm u hi
    have hstep2 : (T Uj)^[j] (V x₀) ≤ h^[j] (V x₀) + d j Uj := by
      linarith [hd_le j hUj_nonneg (hV_nonneg x₀)]
    have hh_le : h^[j] (V x₀) ≤ tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A) := by
      have h1 : h^[j] (V x₀) ≤ h^[j] (α₂ (infDist x₀ A)) :=
        hh_iter_mono j (hV_nonneg x₀) (hα₂.isClassK.nonneg infDist_nonneg) (hbounds x₀).2
      have h2 : h^[j] (α₂ (infDist x₀ A)) ≤ tailMax j hj (α₂ (infDist x₀ A)) :=
        htail_ge j hj _
      linarith [hα₂.isClassK.nonneg (infDist_nonneg (x := x₀) (s := A))]
    have hd_le_dbar : d j Uj ≤ dbar Uj :=
      (Finset.le_sup' (f := fun i ↦ d i Uj) (Finset.mem_range.mpr hj)).trans
        (hdmax_le_dbar Uj hUj_nonneg)
    have hV_le_sum : V (discreteTraj g x₀ u j) ≤
        (tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A)) + dbar Uj := by
      linarith
    rcases le_total (dbar Uj) (tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A)) with
        hdom | hdom
    · have hα_le : α₁ (infDist (discreteTraj g x₀ u j) A) ≤
          2 * (tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A)) :=
        (hbounds _).1.trans (by linarith)
      have harg_nonneg : 0 ≤ 2 * (tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A)) :=
        mul_nonneg zero_le_two
          (add_nonneg (htail_nonneg j hj (hα₂.isClassK.nonneg infDist_nonneg))
            (hα₂.isClassK.nonneg infDist_nonneg))
      have hinv := Dynamics.le_invClassKInf_of_le hα₁ infDist_nonneg harg_nonneg hα_le
      have hβ_eq : β (infDist x₀ A) j =
          Dynamics.invClassKInf α₁ hα₁
            (2 * (tailMax j hj (α₂ (infDist x₀ A)) + α₂ (infDist x₀ A))) := by
        simp [β, hj]
      exact (hβ_eq ▸ hinv).trans (le_max_left _ _)
    · have hα_le : α₁ (infDist (discreteTraj g x₀ u j) A) ≤ γtilde Uj :=
        (hbounds _).1.trans ((by linarith : V (discreteTraj g x₀ u j) ≤ 2 * dbar Uj).trans
          (le_max_left _ _))
      have hinv := Dynamics.le_invClassKInf_of_le hα₁ infDist_nonneg
        (hγtilde.isClassK.nonneg hUj_nonneg) hα_le
      exact hinv.trans (le_max_right _ _)
  · have hjM : M ≤ j := Nat.le_of_not_lt hj
    have htraj : V (discreteTraj g x₀ u j) ≤
        (T Uj)^[M] (V (discreteTraj g x₀ u (j - M))) := by
      have h := htraj_le x₀ u (j - M) M Uj hUj_nonneg fun i hi ↦
        norm_le_inputSupNorm u (by omega)
      rwa [Nat.sub_add_cancel hjM] at h
    have hΓ_bound : (T Uj)^[M] (V (discreteTraj g x₀ u (j - M))) ≤ γtilde Uj :=
      (hΓ_dom hUj_nonneg (hV_nonneg _)).trans
        ((hΓ_le_Γbar Uj hUj_nonneg).trans (le_max_right _ _))
    have hα_le : α₁ (infDist (discreteTraj g x₀ u j) A) ≤ γtilde Uj :=
      (hbounds _).1.trans (htraj.trans hΓ_bound)
    have hinv := Dynamics.le_invClassKInf_of_le hα₁ infDist_nonneg
      (hγtilde.isClassK.nonneg hUj_nonneg) hα_le
    exact hinv.trans (le_max_right _ _)

end Papers.arxiv_2610_00657
