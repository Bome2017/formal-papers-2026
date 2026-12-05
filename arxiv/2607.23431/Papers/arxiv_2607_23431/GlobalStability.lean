module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.PeriodicStability
public import Papers.arxiv_2607_23431.EnergyAbsorbing
public import Papers.arxiv_2607_23431.GlobalAbsorbing

/-!
# Global Asymptotic Stability of Periodic Solutions (Theorem 1.6 and Remark 5.6(4))

Combines the local exponential stability of the $\theta$-periodic mild solution
(`PeriodicStability.lean`) with the large-data global existence and absorbing-ball theorems in the
energy range $\ell \ge 1$ (`EnergyAbsorbing.lean`, all $p \ge 2$) and the low-regularity range
$0 \le \ell \le 1$ (`GlobalAbsorbing.lean`, $p = 2$) to establish global asymptotic stability.

## Main declarations

* `remark5_6_item4_global_stability`: Remark 5.6 Item (4) for all integers $p \ge 2$ and all
  $\ell \ge 1$ — large-data global existence and uniqueness, `IsGloballyStable`, quantitative
  exponential convergence in $H^\ell_{\mathrm{per},0}$ and `yNorm`, and global uniqueness of
  real-valued $\theta$-periodic mild solutions.
* `theorem1_6_global_stability`: Theorem 1.6 for the quadratic ($p = 2$) damped
  BBM equation across the full regularity range $\ell \ge 0$ under the exact forcing hypothesis
  $\sup_{t \ge 0} \|f(t)\|_{H^{\ell - 2}} \le \delta'$.
* `main_theorems_nonvacuity`: concrete intended-domain witness ($\beta = 0, \gamma = 1, \theta = 1$,
  explicit nonzero real-valued $1$-periodic forcing and nonzero real-valued initial datum)
  jointly satisfying Theorems 1.3, 1.4, 1.5, and 1.6 for every $\ell \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology

/-! ### Section 1: Shared Global Stability Bootstrap from Absorbing Ball + Local Stability -/

section GlobalStabilityEngine

private theorem periodic_add_nat_mul' {E : Type*} {θ : ℝ} (hθ : 0 ≤ θ) {f : ℝ → E}
    (hf : ∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → f (t + (n : ℝ) * θ) = f t := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hf (t + (n : ℝ) * θ) (by positivity),
      ih t ht]

private theorem isGenBBMMildSol_shift_periodic' {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ θ : ℝ} (hθ : 0 ≤ θ)
    {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf_per : ∀ t : ℝ, 0 ≤ t → f (t + θ) = f t)
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (n : ℕ) :
    IsGenBBMMildSol p hp hℓ β γ (u ((n : ℝ) * θ)) f (fun t ↦ u (t + (n : ℝ) * θ)) := by
  obtain ⟨hsh_c, hsh_eq⟩ := (isGenBBMMildSol_iff ..).1 (hu.shift (τ := (n : ℝ) * θ) hf
    (by positivity))
  refine (isGenBBMMildSol_iff ..).2 ⟨hsh_c, fun t ht ↦ ?_⟩
  rw [hsh_eq t ht]; congr 1
  exact duhamelInt_congr ht fun s hs ↦ by rw [periodic_add_nat_mul' hθ hf_per n s hs.1]

private theorem tendsto_exp_neg_mul_zero' {C ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-ρ * t)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa only [mul_zero] using h2.const_mul C

private theorem exp_decay_of_entry_at_period {p : ℕ} {hp : 2 ≤ p} {β γ ℓ θ δ_loc C_stab ρ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} (hθ : 0 < θ) (hρ : 0 < ρ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Ici 0))
    (hf_per : ∀ t : ℝ, 0 ≤ t → f (t + θ) = f t)
    {ϕTilde : HPerZero ℓ} {uTilde : ℝ → HPerZero ℓ}
    (huTilde_sol : IsGenBBMMildSol p hp hℓ β γ ϕTilde f uTilde)
    (huTilde_per : ∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t)
    (hstab_ball : ∀ ψ : HPerZero ℓ, ‖ψ‖ ≤ δ_loc →
      ∀ v : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ψ f v →
        ∀ t : ℝ, 0 ≤ t → ‖v t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ψ - ϕTilde‖)
    {ϕ : HPerZero ℓ} {u : ℝ → HPerZero ℓ}
    (hu_sol : IsGenBBMMildSol p hp hℓ β γ ϕ f u)
    {k : ℕ} (hk : ‖u ((k : ℝ) * θ)‖ ≤ δ_loc) :
    ∃ C_u > 0,
      (∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t)) ∧
      (∀ T : ℝ, 0 < T → ∃ C_Y > 0,
        ∀ τ : ℝ, 0 ≤ τ → yNorm τ T (fun t ↦ u t - uTilde t) ≤ C_Y * Real.exp (-ρ * τ)) := by
  have hu_c : ContinuousOn u (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu_sol).1
  have huT_c : ContinuousOn uTilde (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 huTilde_sol).1
  have hdiff_c : ContinuousOn (fun t ↦ u t - uTilde t) (Set.Ici 0) := hu_c.sub huT_c
  set t₀ : ℝ := (k : ℝ) * θ
  have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
  have hu_sh : IsGenBBMMildSol p hp hℓ β γ (u t₀) f (fun s ↦ u (s + t₀)) :=
    isGenBBMMildSol_shift_periodic' hθ.le hf hf_per hu_sol k
  have htail := hstab_ball (u t₀) hk (fun s ↦ u (s + t₀)) hu_sh
  set M₀ : ℝ := supNormIcc 0 t₀ (fun t ↦ u t - uTilde t)
  have hM₀_nn : 0 ≤ M₀ := supNormIcc_nonneg _ _ _
  set C₁ : ℝ := M₀ * Real.exp (ρ * t₀)
  set C₂ : ℝ := C_stab * Real.exp (ρ * t₀) * ‖u t₀ - ϕTilde‖
  set C_u : ℝ := max 1 (max C₁ C₂)
  have hCu_pos : 0 < C_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₁_le : C₁ ≤ C_u := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂_le : C₂ ≤ C_u := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  have hpt : ∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t) := fun t ht ↦ by
    by_cases hle : t ≤ t₀
    · have hmem : t ∈ Set.Icc (0 : ℝ) (0 + t₀) := by rw [zero_add]; exact ⟨ht, hle⟩
      have hsup : ‖u t - uTilde t‖ ≤ M₀ :=
        norm_le_supNormIcc (hdiff_c.mono fun _ hs ↦ hs.1) hmem
      have hexp_ge : 1 ≤ Real.exp (ρ * t₀) * Real.exp (-ρ * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc ‖u t - uTilde t‖ ≤ M₀ * 1 := by linarith
        _ ≤ M₀ * (Real.exp (ρ * t₀) * Real.exp (-ρ * t)) :=
            mul_le_mul_of_nonneg_left hexp_ge hM₀_nn
        _ = C₁ * Real.exp (-ρ * t) := by dsimp only [C₁]; ring
        _ ≤ C_u * Real.exp (-ρ * t) :=
            mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le
    · have hle : t₀ < t := lt_of_not_ge hle
      set s : ℝ := t - t₀
      have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
      have ht_eq : s + t₀ = t := by dsimp only [s]; ring
      have huT_eq : uTilde t = uTilde s := by
        rw [← ht_eq]; exact periodic_add_nat_mul' hθ.le huTilde_per k s hs_nn
      have hdec := htail s hs_nn
      rw [ht_eq, ← huT_eq] at hdec
      have hexp_eq : Real.exp (-ρ * s) = Real.exp (ρ * t₀) * Real.exp (-ρ * t) := by
        rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
      calc ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * s) * ‖u t₀ - ϕTilde‖ := hdec
        _ = C₂ * Real.exp (-ρ * t) := by rw [hexp_eq]; dsimp only [C₂]; ring
        _ ≤ C_u * Real.exp (-ρ * t) :=
            mul_le_mul_of_nonneg_right hC₂_le (Real.exp_pos _).le
  refine ⟨C_u, hCu_pos, hpt, fun T hT ↦ ?_⟩
  refine ⟨(1 + Real.sqrt T) * C_u, by positivity, fun τ hτ ↦ ?_⟩
  have hdiff_τ : ContinuousOn (fun t ↦ u t - uTilde t) (Set.Icc τ (τ + T)) :=
    hdiff_c.mono fun _ hs ↦ hτ.trans hs.1
  have hsup_le : supNormIcc τ T (fun t ↦ u t - uTilde t) ≤ C_u * Real.exp (-ρ * τ) :=
    supNormIcc_le (by positivity) fun s hs ↦
      (hpt s (hτ.trans hs.1)).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.1])) hCu_pos.le
  calc yNorm τ T (fun t ↦ u t - uTilde t)
      ≤ (1 + Real.sqrt T) * supNormIcc τ T (fun t ↦ u t - uTilde t) :=
        yNorm_le_one_add_sqrt_mul_supNormIcc hdiff_τ
    _ ≤ (1 + Real.sqrt T) * (C_u * Real.exp (-ρ * τ)) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
    _ = ((1 + Real.sqrt T) * C_u) * Real.exp (-ρ * τ) := by ring

private theorem global_stability_of_absorbing {p : ℕ} {hp : 2 ≤ p} {β γ ℓ θ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ)
    {δ_abs C_abs : ℝ} (hδabs_pos : 0 < δ_abs) (hCabs_pos : 0 < C_abs)
    (habs : ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ_abs →
      ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
        (∀ t ≥ 0, (f t).IsReal) → (∀ t ≥ 0, ‖f t‖ ≤ M_f) →
          ∀ (ϕ : HPerZero ℓ), ϕ.IsReal →
            ∃ u : ℝ → HPerZero ℓ,
              IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
              (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t ≥ 0, u' t = u t) ∧
              (∀ t ≥ 0, (u t).IsReal) ∧
              (∀ ε > 0, ∃ k : ℕ, ‖u ((k : ℝ) * θ)‖ ≤ C_abs * M_f + ε)) :
    ∃ δ' > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ' →
      ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) →
        (∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
        (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsGenBBMMildSol p hp hℓ β γ ϕTilde f uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ϕTilde.IsReal ∧
            (∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ ϕ : HPerZero ℓ, ϕ.IsReal →
              ∃ u : ℝ → HPerZero ℓ,
                IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
                (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
                (∀ t : ℝ, 0 ≤ t → (u t).IsReal)) ∧
            IsGloballyStable
              (fun u₀ u ↦ u₀.IsReal ∧ IsGenBBMMildSol p hp hℓ β γ u₀ f u) uTilde ∧
            (∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (u : ℝ → HPerZero ℓ),
              ϕ.IsReal → IsGenBBMMildSol p hp hℓ β γ ϕ f u →
                ∃ C_u > 0,
                  (∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t)) ∧
                  (∀ T : ℝ, 0 < T → ∃ C_Y > 0,
                    ∀ τ : ℝ, 0 ≤ τ →
                      yNorm τ T (fun t ↦ u t - uTilde t) ≤ C_Y * Real.exp (-ρ * τ))) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              ϕ'.IsReal → IsGenBBMMildSol p hp hℓ β γ ϕ' f u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) := by
  obtain ⟨δ_f, hδf_pos, δ_loc, hδloc_pos, _, _, C_stab, _, ρ, hρ_pos, hper⟩ :=
    remark5_6_item3_periodic_solution p hp hℓ hγ hθ
  set δ' : ℝ := min δ_f (min δ_abs (δ_loc / (2 * C_abs)))
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  refine ⟨δ', hδ'_pos, fun M_f hM0 hMδ' f hf_cont hf_per hf_real hf_bd ↦ ?_⟩
  have hM_δf : M_f ≤ δ_f := hMδ'.trans (min_le_left _ _)
  have hM_δabs : M_f ≤ δ_abs := hMδ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM_ball : C_abs * M_f ≤ δ_loc / 2 := by
    have h1 : M_f ≤ δ_loc / (2 * C_abs) :=
      hMδ'.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C_abs * M_f ≤ C_abs * (δ_loc / (2 * C_abs)) := mul_le_mul_of_nonneg_left h1 hCabs_pos.le
      _ = δ_loc / 2 := by field_simp [hCabs_pos.ne']
  obtain ⟨ϕTilde, uTilde, huTilde_sol, huTilde_per, _, _, huTilde_real, _, _, hstab_ball, _⟩ :=
    hper f M_f hM0 hM_δf hf_cont hf_per hf_bd
  obtain ⟨hϕT_real, huT_real⟩ := huTilde_real hf_real
  have hglobal_ex : ∀ ϕ : HPerZero ℓ, ϕ.IsReal →
      ∃ u : ℝ → HPerZero ℓ,
        IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
        (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
        (∀ t : ℝ, 0 ≤ t → (u t).IsReal) := fun ϕ hϕ ↦ by
    obtain ⟨u, h1, h2, h3, _⟩ := habs M_f hM0 hM_δabs f hf_cont hf_real hf_bd ϕ hϕ
    exact ⟨u, h1, h2, h3⟩
  have hexp : ∀ (ϕ : HPerZero ℓ) (u : ℝ → HPerZero ℓ),
      ϕ.IsReal → IsGenBBMMildSol p hp hℓ β γ ϕ f u →
        ∃ C_u > 0,
          (∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t)) ∧
          (∀ T : ℝ, 0 < T → ∃ C_Y > 0,
            ∀ τ : ℝ, 0 ≤ τ →
              yNorm τ T (fun t ↦ u t - uTilde t) ≤ C_Y * Real.exp (-ρ * τ)) :=
    fun ϕ u hϕ hu_sol ↦ by
      obtain ⟨w, hw_sol, hw_uniq, _, hw_abs⟩ := habs M_f hM0 hM_δabs f hf_cont hf_real hf_bd ϕ hϕ
      obtain ⟨k, hk⟩ := hw_abs (δ_loc / 2) (half_pos hδloc_pos)
      have hu_eq_w : u ((k : ℝ) * θ) = w ((k : ℝ) * θ) := hw_uniq u hu_sol _ (by positivity)
      have hk_le : ‖u ((k : ℝ) * θ)‖ ≤ δ_loc := by rw [hu_eq_w]; linarith
      exact exp_decay_of_entry_at_period hθ hρ_pos hf_cont hf_per huTilde_sol
        huTilde_per (fun ψ hψ ↦ (hstab_ball ψ hψ).2) hu_sol hk_le
  have hglob_stab : IsGloballyStable
      (fun u₀ u ↦ u₀.IsReal ∧ IsGenBBMMildSol p hp hℓ β γ u₀ f u) uTilde := by
    rw [isGloballyStable_iff]
    rintro u₀ u ⟨hu₀_real, hu_sol⟩
    obtain ⟨C_u, _, hpt, _⟩ := hexp u₀ u hu₀_real hu_sol
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hpt t ht)
      (tendsto_exp_neg_mul_zero' hρ_pos)
  have huniq_per : ∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
      ϕ'.IsReal → IsGenBBMMildSol p hp hℓ β γ ϕ' f u' →
      (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) →
        ∀ t : ℝ, 0 ≤ t → u' t = uTilde t := fun ϕ' u' hϕ' hu'_sol hu'_per t ht ↦ by
    obtain ⟨C_u, _, hpt, _⟩ := hexp ϕ' u' hϕ' hu'_sol
    have hconst : ∀ n : ℕ, ‖u' t - uTilde t‖ ≤ C_u * Real.exp (-ρ * (t + (n : ℝ) * θ)) := fun n ↦ by
      rw [← periodic_add_nat_mul' hθ.le hu'_per n t ht,
        ← periodic_add_nat_mul' hθ.le huTilde_per n t ht]
      exact hpt (t + (n : ℝ) * θ) (by positivity)
    have hlim : Tendsto (fun n : ℕ ↦ C_u * Real.exp (-ρ * (t + (n : ℝ) * θ))) atTop (nhds 0) := by
      have harg : Tendsto (fun n : ℕ ↦ t + (n : ℝ) * θ) atTop atTop :=
        tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hθ)
      exact (tendsto_exp_neg_mul_zero' hρ_pos).comp harg
    exact sub_eq_zero.1 <| norm_eq_zero.1 <|
      le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall hconst)) (norm_nonneg _)
  exact ⟨ϕTilde, uTilde, huTilde_sol, huTilde_per, hϕT_real, huT_real, hglobal_ex, hglob_stab,
    ⟨ρ, hρ_pos, hexp⟩, huniq_per⟩

end GlobalStabilityEngine

/-! ### Section 2: Remark 5.6(4) ($p \ge 2, \ell \ge 1$) and Theorem 1.6 ($p = 2, \ell \ge 0$) -/

section MainGlobalStabilityTheorems

private theorem exists_nat_exp_neg_mul_le' {c A B : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ k : ℕ, A * Real.exp (-c * (k : ℝ)) ≤ B := by
  by_cases hA0 : A = 0
  · exact ⟨0, by rw [hA0, zero_mul]; exact hB.le⟩
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    refine ⟨Nat.ceil (Real.log (A / B) / c), ?_⟩
    have hlog_le : Real.log (A / B) ≤ c * (Nat.ceil (Real.log (A / B) / c) : ℝ) :=
      (div_le_iff₀ hc).1 (Nat.le_ceil _) |>.trans_eq (mul_comm _ _)
    have hexp_le : Real.exp (-c * (Nat.ceil (Real.log (A / B) / c) : ℝ)) ≤ B / A := by
      rw [show B / A = Real.exp (-Real.log (A / B)) by
        rw [Real.exp_neg, Real.exp_log (div_pos hA_pos hB), inv_div]]
      exact Real.exp_le_exp.2 (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_le hA_pos.le).trans_eq (mul_div_cancel₀ B hA_pos.ne')

/-- Remark 5.6 Item (4) for the generalized damped BBM equation in the energy range $\ell \ge 1$
and all integers $p \ge 2$: for sufficiently small real-valued $\theta$-periodic forcing $f$ in
$L^\infty([0, \infty); H^{\ell - 2}_{\mathrm{per},0})$, every real-valued initial datum
$\phi \in H^\ell_{\mathrm{per},0}$ generates a unique global real-valued mild solution that
converges exponentially in $H^\ell_{\mathrm{per},0}$ and $Y^\ell_{\tau, T}$ to the unique
real-valued $\theta$-periodic mild solution $\tilde u$. -/
theorem remark5_6_item4_global_stability (p : ℕ) (hp : 2 ≤ p) {β γ ℓ θ : ℝ} (hℓ : 1 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) :
    ∃ δ' > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ' →
      ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) →
        (∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
        (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕTilde f uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ϕTilde.IsReal ∧
            (∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ ϕ : HPerZero ℓ, ϕ.IsReal →
              ∃ u : ℝ → HPerZero ℓ,
                IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ f u ∧
                (∀ u', IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ f u' →
                  ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
                (∀ t : ℝ, 0 ≤ t → (u t).IsReal)) ∧
            IsGloballyStable
              (fun u₀ u ↦ u₀.IsReal ∧
                IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ u₀ f u) uTilde ∧
            (∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (u : ℝ → HPerZero ℓ),
              ϕ.IsReal → IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ f u →
                ∃ C_u > 0,
                  (∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t)) ∧
                  (∀ T : ℝ, 0 < T → ∃ C_Y > 0,
                    ∀ τ : ℝ, 0 ≤ τ →
                      yNorm τ T (fun t ↦ u t - uTilde t) ≤ C_Y * Real.exp (-ρ * τ))) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              ϕ'.IsReal → IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ' f u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) := by
  obtain ⟨K_f, hKf_pos, habs_ge⟩ := hEll_ge_one_global_absorbing p hp hℓ hγ
  refine global_stability_of_absorbing (p := p) (hp := hp)
    (hℓ := kimKwakExp_le_of_one_le hp hℓ) hγ hθ zero_lt_one (Real.sqrt_pos.2 hKf_pos) ?_
  intro M_f hM0 hM1 f hf_cont hf_real hf_bd ϕ hϕ
  obtain ⟨u, hu_sol, hu_uniq, hu_real, C_ϕ, hCϕ_nn, c, hc_pos, hdecay⟩ :=
    habs_ge M_f hM0 hM1 ϕ hϕ f hf_cont hf_real hf_bd
  refine ⟨u, hu_sol, hu_uniq, hu_real, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_exp_neg_mul_le' (c := c * θ) (A := C_ϕ) (B := ε ^ 2)
    (mul_pos hc_pos hθ) hCϕ_nn (sq_pos_of_pos hε)
  refine ⟨k, ?_⟩
  have h1 := hdecay ((k : ℝ) * θ) (by positivity)
  have hsq : ‖u ((k : ℝ) * θ)‖ ^ 2 ≤ (Real.sqrt K_f * M_f + ε) ^ 2 := by
    have hexp_eq : -c * ((k : ℝ) * θ) = -(c * θ) * (k : ℝ) := by ring
    rw [hexp_eq] at h1
    have hkf_sq : (Real.sqrt K_f * M_f) ^ 2 = K_f * M_f ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKf_pos.le]
    nlinarith [mul_nonneg (Real.sqrt_nonneg K_f) hM0]
  have hrhs_nn : 0 ≤ Real.sqrt K_f * M_f + ε := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs_nn two_ne_zero).1 hsq

/-- Theorem 1.6: global asymptotic stability of the $\theta$-periodic mild
solution for the damped BBM equation across the full regularity range $\ell \ge 0$, under the
exact small-forcing condition $\sup_{t \ge 0} \|f(t)\|_{H^{\ell - 2}} \le \delta'$.
Combines the $I$-method step-down absorbing ball (`GlobalAbsorbing.lean`, $0 \le \ell \le 1$) and
the energy-range absorbing ball (`EnergyAbsorbing.lean`, $\ell \ge 1$). -/
theorem theorem1_6_global_stability {β γ ℓ θ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) :
    ∃ δ' > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ' →
      ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) →
        (∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
        (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsBBMMildSol hℓ β γ ϕTilde f uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ϕTilde.IsReal ∧
            (∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ ϕ : HPerZero ℓ, ϕ.IsReal →
              ∃ u : ℝ → HPerZero ℓ,
                IsBBMMildSol hℓ β γ ϕ f u ∧
                (∀ u', IsBBMMildSol hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
                (∀ t : ℝ, 0 ≤ t → (u t).IsReal)) ∧
            IsGloballyStable
              (fun u₀ u ↦ u₀.IsReal ∧ IsBBMMildSol hℓ β γ u₀ f u) uTilde ∧
            (∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (u : ℝ → HPerZero ℓ),
              ϕ.IsReal → IsBBMMildSol hℓ β γ ϕ f u →
                ∃ C_u > 0,
                  (∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ * t)) ∧
                  (∀ T : ℝ, 0 < T → ∃ C_Y > 0,
                    ∀ τ : ℝ, 0 ≤ τ →
                      yNorm τ T (fun t ↦ u t - uTilde t) ≤ C_Y * Real.exp (-ρ * τ))) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              ϕ'.IsReal → IsBBMMildSol hℓ β γ ϕ' f u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) := by
  by_cases hℓ1 : ℓ ≤ 1
  · obtain ⟨δ_abs, hδabs_pos, C_abs, hCabs_pos, habs_lt⟩ :=
      hEll_lt_one_global_absorbing hℓ hℓ1 hγ
    exact global_stability_of_absorbing (p := 2) (hp := le_rfl)
      (hℓ := kimKwakExp_two_le hℓ) hγ hθ hδabs_pos hCabs_pos (habs_lt θ hθ)
  · exact remark5_6_item4_global_stability 2 le_rfl (le_of_not_ge hℓ1) hγ hθ

end MainGlobalStabilityTheorems

/-! ### Section 3: Concrete Intended-Domain Non-Vacuity Witness for Theorems 1.3–1.6 -/

section NonVacuityWitness

private def witnessCos (ℓ : ℝ) : HPerZero ℓ :=
  HPerZero.single (1 : ℤ) one_ne_zero (1 / 2 : ℂ) +
    HPerZero.single (-1 : ℤ) (neg_ne_zero.2 one_ne_zero) (1 / 2 : ℂ)

private def witnessSin (ℓ : ℝ) : HPerZero ℓ :=
  HPerZero.single (1 : ℤ) one_ne_zero (-Complex.I / 2) +
    HPerZero.single (-1 : ℤ) (neg_ne_zero.2 one_ne_zero) (Complex.I / 2)

private theorem coeff_witnessCos (ℓ : ℝ) (k : ℤ) :
    (witnessCos ℓ).1.coeff k = if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0 := by
  simp only [witnessCos, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | norm_num

private theorem coeff_witnessSin (ℓ : ℝ) (k : ℤ) :
    (witnessSin ℓ).1.coeff k =
      if k = 1 then -Complex.I / 2 else if k = -1 then Complex.I / 2 else 0 := by
  simp only [witnessSin, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | simp

private theorem witnessCos_isReal (ℓ : ℝ) : (witnessCos ℓ).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_witnessCos, coeff_witnessCos]
  split_ifs <;> first | omega | norm_num

private theorem witnessSin_isReal (ℓ : ℝ) : (witnessSin ℓ).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_witnessSin, coeff_witnessSin]
  split_ifs <;> first | omega | simp [Complex.conj_I]

private theorem witnessCos_ne_zero (ℓ : ℝ) : witnessCos ℓ ≠ 0 := by
  intro h
  have hc := congrArg (fun u : HPerZero ℓ ↦ u.1.coeff 1) h
  rw [coeff_witnessCos] at hc
  simp at hc

private theorem witnessSin_ne_zero (ℓ : ℝ) : witnessSin ℓ ≠ 0 := by
  intro h
  have hc := congrArg (fun u : HPerZero ℓ ↦ u.1.coeff 1) h
  rw [coeff_witnessSin] at hc
  simp [Complex.I_ne_zero] at hc

/-- Non-vacuity witness for Theorems 1.3–1.6 at explicit damping parameters
$(\beta, \gamma, \theta, T) = (0, 1, 1, 1)$ and arbitrary $\ell \ge 0$: there exist a nonzero
real-valued initial datum $\phi = c \cos(2\pi x) \in H^\ell_{\mathrm{per},0}$ and a nonzero
continuous $1$-periodic real-valued forcing $f(t) = \varepsilon \sin(2\pi t) \sin(2\pi x) \in
H^{\ell - 2}_{\mathrm{per},0}$ (with $f(1/4) \neq 0$) simultaneously satisfying all hypotheses and
conclusions of Theorems 1.3, 1.4, 1.5, and 1.6. -/
theorem main_theorems_nonvacuity {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    let β : ℝ := 0
    let γ : ℝ := 1
    let θ : ℝ := 1
    let T : ℝ := 1
    max 0 (-β / (4 * Real.pi ^ 2)) < γ ∧
    ∃ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ϕ ≠ 0 ∧ ϕ.IsReal ∧
      f (1 / 4) ≠ 0 ∧ ContinuousOn f (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) ∧ (∀ t : ℝ, 0 ≤ t → (f t).IsReal) ∧
      ∃ (u : ℝ → HPerZero ℓ) (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
        IsBBMMildSol hℓ β γ ϕ f u ∧
        IsBBMMildSol hℓ β γ ϕTilde f uTilde ∧
        (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
        ϕTilde.IsReal ∧ (∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
        IsLocallyStable (fun u₀ v ↦ IsBBMMildSol hℓ β γ u₀ f v) uTilde ∧
        IsGloballyStable (fun u₀ v ↦ u₀.IsReal ∧ IsBBMMildSol hℓ β γ u₀ f v) uTilde ∧
        (∃ C₃ > 0, ∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ C₃) ∧
        (∃ C₄ > 0, ∃ ρ₄ > 0, ∀ τ : ℝ, 0 ≤ τ →
          yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C₄ * Real.exp (-ρ₄ * τ)) ∧
        (∃ C_u > 0, ∃ ρ₆ > 0, ∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_u * Real.exp (-ρ₆ * t)) := by
  have hγ : max (0 : ℝ) (-(0 : ℝ) / (4 * Real.pi ^ 2)) < 1 := by simp
  refine ⟨hγ, ?_⟩
  obtain ⟨δ₃, hδ₃_pos, C₃, hC₃_pos, h13⟩ := theorem1_3_well_posedness (β := 0) (γ := 1) (T := 1)
    hℓ hγ zero_lt_one
  obtain ⟨δ₄, hδ₄_pos, C₄, hC₄_pos, ρ₄, hρ₄_pos, h14⟩ :=
    theorem1_4_asymptotic_periodicity (β := 0) (γ := 1) (θ := 1) (T := 1)
      hℓ hγ zero_lt_one zero_lt_one
  obtain ⟨δ₅, hδ₅_pos, _, _, _, _, _, _, _, _, h15⟩ :=
    theorem1_5_periodic_solution (β := 0) (γ := 1) (θ := 1) hℓ hγ zero_lt_one
  obtain ⟨δ₆, hδ₆_pos, h16⟩ :=
    theorem1_6_global_stability (β := 0) (γ := 1) (θ := 1) hℓ hγ zero_lt_one
  set δ : ℝ := min (min δ₃ δ₄) (min δ₅ δ₆)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hcos_pos : 0 < ‖witnessCos ℓ‖ := norm_pos_iff.2 (witnessCos_ne_zero ℓ)
  have hsin_pos : 0 < ‖witnessSin (ℓ - 2)‖ := norm_pos_iff.2 (witnessSin_ne_zero (ℓ - 2))
  set c : ℝ := δ / (4 * ‖witnessCos ℓ‖)
  set ε : ℝ := δ / (4 * ‖witnessSin (ℓ - 2)‖)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let ϕ : HPerZero ℓ := c • witnessCos ℓ
  let f : ℝ → HPerZero (ℓ - 2) := fun t ↦ (ε * Real.sin (2 * Real.pi * t)) • witnessSin (ℓ - 2)
  have hϕ_ne : ϕ ≠ 0 := smul_ne_zero hc_pos.ne' (witnessCos_ne_zero ℓ)
  have hϕ_real : ϕ.IsReal := (witnessCos_isReal ℓ).smul_real c
  have hϕ_norm : ‖ϕ‖ = δ / 4 := by
    dsimp only [ϕ, c]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hcos_pos.ne']
  have hf_at : f (1 / 4) ≠ 0 := by
    dsimp only [f]
    have hsin_val : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin_val, mul_one]
    exact smul_ne_zero hε_pos.ne' (witnessSin_ne_zero (ℓ - 2))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).smul
      continuous_const).continuousOn
  have hf_per : ∀ t : ℝ, 0 ≤ t → f (t + 1) = f t := fun t _ ↦ by
    dsimp only [f]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hf_real : ∀ t : ℝ, 0 ≤ t → (f t).IsReal := fun t _ ↦
    (witnessSin_isReal (ℓ - 2)).smul_real _
  have hf_bd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ δ / 4 := fun t _ ↦ by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have h1 : |Real.sin (2 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
    calc ε * |Real.sin (2 * Real.pi * t)| * ‖witnessSin (ℓ - 2)‖
        ≤ ε * 1 * ‖witnessSin (ℓ - 2)‖ := by gcongr
      _ = δ / 4 := by dsimp only [ε]; field_simp [hsin_pos.ne']
  have hMf_nn : 0 ≤ δ / 4 := by positivity
  have hsmall3 : ‖ϕ‖ + δ / 4 ≤ δ₃ := by
    have : δ ≤ δ₃ := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hϕ_norm]
  have hsmall4 : ‖ϕ‖ + δ / 4 ≤ δ₄ := by
    have : δ ≤ δ₄ := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hϕ_norm]
  have hsmall5 : δ / 4 ≤ δ₅ := by
    have : δ ≤ δ₅ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsmall6 : δ / 4 ≤ δ₆ := by
    have : δ ≤ δ₆ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨u₃, hu₃_sol, hu₃_uniq, hu₃_y, _⟩ := h13 ϕ f (δ / 4) hMf_nn hf_cont hf_bd hsmall3
  obtain ⟨u₄, hu₄_sol, _, _, _, hu₄_asy⟩ := h14 ϕ f (δ / 4) hMf_nn hf_cont hf_per hf_bd hsmall4
  obtain ⟨ϕ₅, u₅, hu₅_sol, hu₅_per, _, _, hu₅_real, _, hloc₅, _, _⟩ :=
    h15 f (δ / 4) hMf_nn hsmall5 hf_cont hf_per hf_bd
  obtain ⟨ϕTilde, uTilde, huT_sol, huT_per, hϕT_real, huT_real, _, hglob, ⟨ρ₆, hρ₆_pos, hexp₆⟩,
    huniq₆⟩ := h16 (δ / 4) hMf_nn hsmall6 f hf_cont hf_per hf_real hf_bd
  have hu₅_eq_uT : ∀ t : ℝ, 0 ≤ t → u₅ t = uTilde t :=
    huniq₆ ϕ₅ u₅ (hu₅_real hf_real).1 hu₅_sol hu₅_per
  have hloc_uT : IsLocallyStable (fun u₀ v ↦ IsBBMMildSol hℓ 0 1 u₀ f v) uTilde := by
    rw [isLocallyStable_iff] at hloc₅ ⊢
    obtain ⟨δ_l, hδl_pos, hloc⟩ := hloc₅
    refine ⟨δ_l, hδl_pos, fun u₀ v hu₀ hv ↦ ?_⟩
    have hu₀' : ‖u₀ - u₅ 0‖ ≤ δ_l := by rwa [hu₅_eq_uT 0 le_rfl]
    exact (hloc u₀ v hu₀' hv).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by rw [hu₅_eq_uT t ht])
  have hu₄_eq_u₃ : ∀ t : ℝ, 0 ≤ t → u₄ t = u₃ t := hu₃_uniq u₄ hu₄_sol
  have hu₄_y : ∀ τ : ℝ, 0 ≤ τ → yNorm τ 1 u₄ ≤ C₃ * (‖ϕ‖ + δ / 4) := fun τ hτ ↦ by
    rw [yNorm_congr fun s hs ↦ hu₄_eq_u₃ s (hτ.trans hs.1)]
    exact hu₃_y τ hτ
  obtain ⟨C_u, hCu_pos, hpt₆, _⟩ := hexp₆ ϕ u₄ hϕ_real hu₄_sol
  exact ⟨ϕ, f, hϕ_ne, hϕ_real, hf_at, hf_cont, hf_per, hf_real, u₄, ϕTilde, uTilde, hu₄_sol,
    huT_sol, huT_per, hϕT_real, huT_real, hloc_uT, hglob,
    ⟨C₃ * (‖ϕ‖ + δ / 4), by rw [hϕ_norm]; positivity, hu₄_y⟩,
    ⟨C₄, hC₄_pos, ρ₄, hρ₄_pos, hu₄_asy⟩, ⟨C_u, hCu_pos, ρ₆, hρ₆_pos, hpt₆⟩⟩

end NonVacuityWitness

end Papers.arxiv_2607_23431

end
