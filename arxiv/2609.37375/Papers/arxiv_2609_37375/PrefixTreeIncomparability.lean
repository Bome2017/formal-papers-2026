module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.CoherentRecords
public import Papers.arxiv_2609_37375.Ultrametric

/-!
# Prefix Tree Ultrametric and Topological Incomparability

This module formalizes Remark 5.5 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `prefixTreeDist`, `prefixTreeDist_ultrametric`, `PrefixTreeHistory`: the first-disagreement
  ultrametric $\delta_0(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 2^{-\min\{m : \Omega_m \neq
  \Theta_m\}}$ and its `MetricSpace` realization.
* `agreePrefixHistory`, `northPoleHistory`, `powerLawSphereHistory`: explicit prefix-agreeing and
  spin-coherent history families on $\mathbb{S}^2$.
* `prefixTreeDist_to_zero_while_consistencyRate_eq_one`,
  `prefixTreeDist_eq_one_while_consistencyRate_eq_zero`,
  `prefixTreeDist_eq_one_while_consistencyRate_tendsto_zero`: explicit witnesses in both
  directions showing that neither $\delta_0$ nor $\delta$ refines the other, including
  spin-coherent histories on $\mathbb{S}^2$ with $\delta_0 = 1$, $\sum_m b_m = \infty$, and
  $\delta = 0$ (or $\delta = 1 / (k + 2) \to 0$).

## Source correspondence

* Section 5 and Remark 5.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

private lemma cast_succ_pos' (m : ℕ) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos m

/-!
## 2. Prefix Tree Ultrametric and Topological Incomparability (Remark 5.5)
-/

section PrefixTreeDist

variable {X : Type*}

/-- The first-disagreement prefix tree ultrametric $\delta_0(\boldsymbol{\Omega},
\boldsymbol{\Theta})$ on `History X`, equal to $0$ when $\boldsymbol{\Omega} =
\boldsymbol{\Theta}$ and $(1 / 2)^{\min\{m : \Omega_m \neq \Theta_m\}}$ when
$\boldsymbol{\Omega} \neq \boldsymbol{\Theta}$. -/
noncomputable def prefixTreeDist (Ω Θ : History X) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, Ω m ≠ Θ m then (1 / 2 : ℝ) ^ Nat.find h else 0

@[simp]
theorem prefixTreeDist_self (Ω : History X) : prefixTreeDist Ω Ω = 0 := by
  classical
  unfold prefixTreeDist
  simp

theorem prefixTreeDist_comm (Ω Θ : History X) :
    prefixTreeDist Ω Θ = prefixTreeDist Θ Ω := by
  classical
  unfold prefixTreeDist
  split_ifs with h h' h'
  · congr 1
    refine (Nat.find_eq_iff h).mpr ⟨(Nat.find_spec h').symm, fun k hk hne => ?_⟩
    exact Nat.find_min h' hk hne.symm
  · rcases h with ⟨m, hm⟩
    exact (h' ⟨m, hm.symm⟩).elim
  · rcases h' with ⟨m, hm⟩
    exact (h ⟨m, hm.symm⟩).elim
  · rfl

theorem prefixTreeDist_nonneg (Ω Θ : History X) : 0 ≤ prefixTreeDist Ω Θ := by
  classical
  unfold prefixTreeDist
  split_ifs with h
  · positivity
  · exact le_rfl

theorem prefixTreeDist_le_one (Ω Θ : History X) : prefixTreeDist Ω Θ ≤ 1 := by
  classical
  unfold prefixTreeDist
  split_ifs with h
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

theorem prefixTreeDist_eq_zero_iff (Ω Θ : History X) :
    prefixTreeDist Ω Θ = 0 ↔ Ω = Θ := by
  classical
  unfold prefixTreeDist
  split_ifs with h
  · refine ⟨fun h0 => ?_, fun heq => ?_⟩
    · exfalso
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ Nat.find h := by positivity
      linarith
    · subst heq
      rcases h with ⟨m, hm⟩
      exact (hm rfl).elim
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    ext m
    by_contra hne
    exact h ⟨m, hne⟩

theorem prefixTreeDist_eq_one_of_ne_zero {Ω Θ : History X} (h0 : Ω 0 ≠ Θ 0) :
    prefixTreeDist Ω Θ = 1 := by
  classical
  unfold prefixTreeDist
  have hex : ∃ m : ℕ, Ω m ≠ Θ m := ⟨0, h0⟩
  simp only [hex, ↓reduceDIte]
  have hfind : Nat.find hex = 0 :=
    (Nat.find_eq_iff hex).mpr ⟨h0, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  rw [hfind, pow_zero]

private lemma half_pow_le_prefixTreeDist_of_ne {Ω Θ : History X} {m : ℕ}
    (h : Ω m ≠ Θ m) : (1 / 2 : ℝ) ^ m ≤ prefixTreeDist Ω Θ := by
  classical
  unfold prefixTreeDist
  split_ifs with hex
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.find_min' hex h)
  · exact (hex ⟨m, h⟩).elim

/-- Strong triangle inequality for the first-disagreement prefix tree distance $\delta_0$. -/
theorem prefixTreeDist_ultrametric (Ω Θ Ξ : History X) :
    prefixTreeDist Ω Ξ ≤ max (prefixTreeDist Ω Θ) (prefixTreeDist Θ Ξ) := by
  classical
  conv_lhs => unfold prefixTreeDist
  split_ifs with hΩΞ
  · set m₀ := Nat.find hΩΞ
    have hm₀ : Ω m₀ ≠ Ξ m₀ := Nat.find_spec hΩΞ
    by_cases h1 : Ω m₀ ≠ Θ m₀
    · exact le_trans (half_pow_le_prefixTreeDist_of_ne h1) (le_max_left _ _)
    · push Not at h1
      exact le_trans (half_pow_le_prefixTreeDist_of_ne fun h2 => hm₀ (h1.trans h2))
        (le_max_right _ _)
  · exact le_max_of_le_left (prefixTreeDist_nonneg Ω Θ)

end PrefixTreeDist

/-- Wrapper type equipping `History X` with the prefix tree ultrametric `prefixTreeDist` as a
`MetricSpace` without creating instance diamonds on `ℕ → X`. -/
@[ext]
structure PrefixTreeHistory (X : Type*) where
  /-- Underlying outcome history in $X^\infty$. -/
  toHistory : History X

namespace PrefixTreeHistory

variable {X : Type*}

noncomputable instance instDist : Dist (PrefixTreeHistory X) where
  dist x y := prefixTreeDist x.toHistory y.toHistory

@[simp]
theorem dist_mk (Ω Θ : History X) :
    dist (PrefixTreeHistory.mk Ω) (PrefixTreeHistory.mk Θ) = prefixTreeDist Ω Θ := by
  rfl

theorem dist_ultrametric (x y z : PrefixTreeHistory X) :
    dist x z ≤ max (dist x y) (dist y z) :=
  prefixTreeDist_ultrametric x.toHistory y.toHistory z.toHistory

noncomputable instance instMetricSpace : MetricSpace (PrefixTreeHistory X) where
  dist_self x := prefixTreeDist_self x.toHistory
  dist_comm x y := prefixTreeDist_comm x.toHistory y.toHistory
  dist_triangle x y z := by
    change prefixTreeDist x.toHistory z.toHistory ≤
      prefixTreeDist x.toHistory y.toHistory + prefixTreeDist y.toHistory z.toHistory
    linarith [prefixTreeDist_ultrametric x.toHistory y.toHistory z.toHistory,
      max_le_add_of_nonneg (prefixTreeDist_nonneg x.toHistory y.toHistory)
        (prefixTreeDist_nonneg y.toHistory z.toHistory)]
  eq_of_dist_eq_zero {x y} h := by
    ext1
    exact (prefixTreeDist_eq_zero_iff x.toHistory y.toHistory).mp h

end PrefixTreeHistory

/-- History agreeing with $\omega_0$ for the first $n$ steps ($m < n$) and taking value $\omega_1$
for all $m \ge n$. -/
def agreePrefixHistory {X : Type*} (ω₀ ω₁ : X) (n : ℕ) : History X :=
  fun m => if m < n then ω₀ else ω₁

/-- Prefix-tree incomparability (Direction 1): if $F(\omega_0, \omega_1) < 1$, the sequence
of histories $\boldsymbol{\Omega}^{(n)} = \mathrm{agreePrefixHistory}\ \omega_0\ \omega_1\ n$
agrees with the constant history $\boldsymbol{\Omega} = (\omega_0, \omega_0, \dots)$ on $m < n$ so
that $\delta_0(\boldsymbol{\Omega}^{(n)}, \boldsymbol{\Omega}) = (1 / 2)^n \to 0$ as $n \to \infty$,
while $\delta(\boldsymbol{\Omega}^{(n)}, \boldsymbol{\Omega}) = 1$ for every $n$. -/
theorem prefixTreeDist_to_zero_while_consistencyRate_eq_one
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : RecordFamily X H) {ω₀ ω₁ : X} (hF : r.twoPointFidelity ω₀ ω₁ < 1) :
    let Ω : History X := fun _ => ω₀
    let Ωseq : ℕ → History X := agreePrefixHistory ω₀ ω₁
    (∀ n : ℕ, ∀ m < n, Ωseq n m = Ω m) ∧
      (∀ n : ℕ, prefixTreeDist (Ωseq n) Ω = (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ => prefixTreeDist (Ωseq n) Ω) atTop (𝓝 0) ∧
      (∀ n : ℕ, r.consistencyRate (Ωseq n) Ω = 1) := by
  intro Ω Ωseq
  have hne : ω₁ ≠ ω₀ := by
    intro heq
    subst heq
    rw [r.twoPointFidelity_self] at hF
    exact lt_irrefl 1 hF
  have hdist : ∀ n : ℕ, prefixTreeDist (Ωseq n) Ω = (1 / 2 : ℝ) ^ n := by
    intro n
    classical
    unfold prefixTreeDist
    have hex : ∃ m : ℕ, Ωseq n m ≠ Ω m := ⟨n, by simp [Ωseq, Ω, agreePrefixHistory, hne]⟩
    simp only [hex, ↓reduceDIte]
    have hfind : Nat.find hex = n :=
      (Nat.find_eq_iff hex).mpr ⟨by simp [Ωseq, Ω, agreePrefixHistory, hne],
        fun k hk => by simp [Ωseq, Ω, agreePrefixHistory, hk]⟩
    rw [hfind]
  refine ⟨fun n m hm => by simp [Ωseq, Ω, agreePrefixHistory, hm], hdist, ?_, fun n => ?_⟩
  · simp_rw [hdist]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · rw [r.consistencyRate_def]
    have hev : r.stepDefect (Ωseq n) Ω =ᶠ[atTop] fun _ => 1 - r.twoPointFidelity ω₁ ω₀ := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨n, fun m hm => ?_⟩
      have hnotlt : ¬ m < n := not_lt.mpr hm
      rw [r.stepDefect_def, r.stepFidelity_def]
      simp [Ωseq, Ω, agreePrefixHistory, hnotlt]
    rw [convergenceExponent_eq_of_eventuallyEq hev]
    rw [r.twoPointFidelity_comm ω₁ ω₀]
    exact convergenceExponent_const (sub_pos.mpr hF)

/-- Constant north-pole history $\Omega_m = (0, 0)$ on $\mathbb{S}^2$. -/
def northPoleHistory : History SphereLabel :=
  fun _ => ⟨0, 0⟩

/-- Spin-coherent polar history $\Theta^{(s)}_m = ((m + 1)^{-s / 2}, 0)$ with power-law polar
colatitude separation $d(\Omega_m, \Theta^{(s)}_m) = (m + 1)^{-s / 2}$ from the north pole. -/
noncomputable def powerLawSphereHistory (s : ℝ) : History SphereLabel :=
  fun m => ⟨((m + 1 : ℕ) : ℝ) ^ (-s / 2), 0⟩

private lemma sphereGeodesicDist_northPole_powerLaw {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    sphereGeodesicDist (northPoleHistory m) (powerLawSphereHistory s m) =
      ((m + 1 : ℕ) : ℝ) ^ (-s / 2) := by
  set θm : ℝ := ((m + 1 : ℕ) : ℝ) ^ (-s / 2)
  have hbase_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hθ_nn : 0 ≤ θm := Real.rpow_nonneg (by linarith) _
  have hθ_le_one : θm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase_ge (by linarith)
  have hθ_le_pi : θm ≤ Real.pi := le_trans hθ_le_one (by linarith [Real.two_le_pi])
  rw [sphereGeodesicDist_eq_arccos]
  change Real.arccos (Real.cos 0 * Real.cos θm +
    Real.sin 0 * Real.sin θm * Real.cos (0 - 0)) = θm
  rw [Real.cos_zero, Real.sin_zero, zero_mul, zero_mul, add_zero, one_mul]
  exact Real.arccos_cos hθ_nn hθ_le_pi

private lemma spinCoherent_powerLaw_asymptotics {twoS : ℕ} (hS : 1 ≤ twoS) {s : ℝ} (hs : 0 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤
            (spinCoherentFamily twoS).stepDefect northPoleHistory (powerLawSphereHistory s) m ∧
          (spinCoherentFamily twoS).stepDefect northPoleHistory (powerLawSphereHistory s) m ≤
            c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s) := by
  set S : ℝ := (twoS : ℝ) / 2
  have hS_pos : 0 < S := by
    dsimp [S]
    have : (1 : ℝ) ≤ (twoS : ℝ) := by exact_mod_cast hS
    linarith
  have hexp_lt : Real.exp (-1 / 4 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  set c₁ : ℝ := (1 - Real.exp (-1 / 4)) * S
  set c₂ : ℝ := S
  have hc₁_pos : 0 < c₁ := mul_pos (sub_pos.mpr hexp_lt) hS_pos
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp [c₁, c₂]
    have : 1 - Real.exp (-1 / 4) ≤ 1 := by linarith [Real.exp_pos (-1 / 4 : ℝ)]
    nlinarith
  have hev_le_one : ∀ᶠ m : ℕ in atTop, S * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (Real.exp (Real.log S / s)), fun m hm => ?_⟩
    have hexp_le : Real.exp (Real.log S / s) ≤ ((m + 1 : ℕ) : ℝ) := by
      have h1 : Real.exp (Real.log S / s) ≤ (Nat.ceil (Real.exp (Real.log S / s)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (Real.log S / s)) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans hm (Nat.le_succ m)
      exact h1.trans h2
    have hlog_le : Real.log S / s ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp (Real.log S / s)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hmul : Real.log S ≤ Real.log ((m + 1 : ℕ) : ℝ) * s :=
      (div_le_iff₀ hs).mp hlog_le
    have hrpow_le : ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ S⁻¹ := by
      rw [Real.rpow_def_of_pos (cast_succ_pos' m), ← Real.exp_log (inv_pos.mpr hS_pos),
        Real.log_inv]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      S * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ S * S⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hS_pos.le
      _ = 1 := mul_inv_cancel₀ hS_pos.ne'
  refine ⟨c₁, c₂, hc₁_pos, hc₁₂, hev_le_one.mono fun m hm_le => ?_⟩
  have hd := sphereGeodesicDist_northPole_powerLaw hs.le m
  have hd_sq : sphereGeodesicDist (northPoleHistory m) (powerLawSphereHistory s m) ^ 2 =
      ((m + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (cast_succ_pos' m).le]
    congr 1
    push_cast
    ring
  obtain ⟨hlow, hhigh⟩ :=
    spinCoherent_defect_sharp_bounds hS (northPoleHistory m) (powerLawSphereHistory s m)
  rw [(spinCoherentFamily twoS).stepDefect_def, (spinCoherentFamily twoS).stepFidelity_def]
  change (1 - Real.exp (-1 / 4)) *
      min 1 (S * sphereGeodesicDist (northPoleHistory m)
        (powerLawSphereHistory s m) ^ 2) ≤ _ at hlow
  change _ ≤
      min 1 (S * sphereGeodesicDist (northPoleHistory m)
        (powerLawSphereHistory s m) ^ 2) at hhigh
  rw [hd_sq, min_eq_right hm_le] at hlow hhigh
  exact ⟨by dsimp [c₁]; linarith, hhigh⟩

/-- Prefix-tree incomparability (Direction 2, marginal pair): for any spin $S \ge 1/2$
(`1 ≤ twoS`), the north-pole history $\boldsymbol{\Omega}$ and the marginal polar history
$\boldsymbol{\Theta} = \mathrm{powerLawSphereHistory}\ 1$ disagree at step $m = 0$ so
$\delta_0(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 1$, have non-summable Bures defects
$\sum_m b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \infty$, yet satisfy
$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$. -/
theorem prefixTreeDist_eq_one_while_consistencyRate_eq_zero {twoS : ℕ} (hS : 1 ≤ twoS) :
    let Ω : History SphereLabel := northPoleHistory
    let Θ : History SphereLabel := powerLawSphereHistory 1
    prefixTreeDist Ω Θ = 1 ∧
      ¬ Summable ((spinCoherentFamily twoS).stepDefect Ω Θ) ∧
      (spinCoherentFamily twoS).consistencyRate Ω Θ = 0 := by
  intro Ω Θ
  have h0 : Ω 0 ≠ Θ 0 := by
    intro heq
    have hθ := congrArg SphereLabel.θ heq
    dsimp [Ω, Θ, northPoleHistory, powerLawSphereHistory] at hθ
    norm_num at hθ
  have hasymp := spinCoherent_powerLaw_asymptotics hS zero_lt_one
  have hrpow := (convergenceExponent_rpow_neg
    ((spinCoherentFamily twoS).stepDefect_nonneg Ω Θ)
    ⟨1, (spinCoherentFamily twoS).stepDefect_le_one Ω Θ⟩
    hasymp).2.1 rfl
  rw [(spinCoherentFamily twoS).consistencyRate_def]
  exact ⟨prefixTreeDist_eq_one_of_ne_zero h0, hrpow.1, hrpow.2⟩

/-- Prefix-tree incomparability (Direction 2, topological non-refinement sequence): for
$2S \ge 1$, the sequence $\boldsymbol{\Theta}^{(k)} =
\mathrm{powerLawSphereHistory}(1 - 1 / (k + 2))$ stays at maximal prefix distance
$\delta_0(\boldsymbol{\Theta}^{(k)}, \boldsymbol{\Omega}) = 1$ from $\boldsymbol{\Omega}$ and
lies in distinct merger classes ($\sum_m b_m = \infty$) for every $k$, while its consistency rate
$\delta(\boldsymbol{\Theta}^{(k)}, \boldsymbol{\Omega}) = 1 / (k + 2) \to 0$ as $k \to \infty$. -/
theorem prefixTreeDist_eq_one_while_consistencyRate_tendsto_zero {twoS : ℕ} (hS : 1 ≤ twoS) :
    let Ω : History SphereLabel := northPoleHistory
    let Θseq : ℕ → History SphereLabel :=
      fun k => powerLawSphereHistory (1 - 1 / ((k : ℝ) + 2))
    (∀ k : ℕ, prefixTreeDist (Θseq k) Ω = 1) ∧
      (∀ k : ℕ, ¬ Summable ((spinCoherentFamily twoS).stepDefect (Θseq k) Ω)) ∧
      (∀ k : ℕ, (spinCoherentFamily twoS).consistencyRate (Θseq k) Ω = 1 / ((k : ℝ) + 2)) ∧
      Tendsto (fun k : ℕ => (spinCoherentFamily twoS).consistencyRate (Θseq k) Ω)
        atTop (𝓝 0) := by
  intro Ω Θseq
  have h_each : ∀ k : ℕ,
      prefixTreeDist (Θseq k) Ω = 1 ∧
        ¬ Summable ((spinCoherentFamily twoS).stepDefect (Θseq k) Ω) ∧
        (spinCoherentFamily twoS).consistencyRate (Θseq k) Ω = 1 / ((k : ℝ) + 2) := by
    intro k
    set s : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv_lt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2_pos]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs_pos : 0 < s := sub_pos.mpr hdiv_lt
    have hs_lt : s < 1 := by
      dsimp [s]
      linarith [one_div_pos.mpr hk2_pos]
    have h0 : Θseq k 0 ≠ Ω 0 := by
      intro heq
      have hθ := congrArg SphereLabel.θ heq
      dsimp [Ω, Θseq, northPoleHistory, powerLawSphereHistory] at hθ
      norm_num at hθ
    have hasymp := spinCoherent_powerLaw_asymptotics hS hs_pos
    have hrpow := (convergenceExponent_rpow_neg
      ((spinCoherentFamily twoS).stepDefect_nonneg Ω (Θseq k))
      ⟨1, (spinCoherentFamily twoS).stepDefect_le_one Ω (Θseq k)⟩
      hasymp).2.2 ⟨hs_pos.le, hs_lt⟩
    have hsymm_defect : (spinCoherentFamily twoS).stepDefect (Θseq k) Ω =
        (spinCoherentFamily twoS).stepDefect Ω (Θseq k) := by
      ext m
      exact (spinCoherentFamily twoS).stepDefect_comm (Θseq k) Ω m
    have hrate : (spinCoherentFamily twoS).consistencyRate (Θseq k) Ω = 1 / ((k : ℝ) + 2) := by
      rw [(spinCoherentFamily twoS).consistencyRate_comm,
        (spinCoherentFamily twoS).consistencyRate_def, hrpow.2]
      dsimp [s]
      ring
    exact ⟨prefixTreeDist_eq_one_of_ne_zero h0, by rw [hsymm_defect]; exact hrpow.1, hrate⟩
  refine ⟨fun k => (h_each k).1, fun k => (h_each k).2.1, fun k => (h_each k).2.2, ?_⟩
  simp_rw [fun k => (h_each k).2.2, one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Papers.arxiv_2609_37375
