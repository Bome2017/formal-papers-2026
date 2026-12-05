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

public import Papers.arxiv_2609_37375.Basic
public import Papers.arxiv_2609_37375.Ultrametric

/-!
# Descent to the Merger Quotient and Coarse-Graining Filtration

This module formalizes Corollary 5.6 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `RecordFamily.consistencyRate_eq_zero_of_mergerEquiv`,
  `RecordFamily.consistencyRate_wellDefined_on_merger`,
  `RecordFamily.consistencyRate_eq_zero_iff_tendsto_posLog`, `RecordFamily.marginalStratum_iff`:
  vanishing of $\delta$ on merger classes and subpolynomial accumulated-defect characterization.
* `familyMergerSetoid`, `FamilyMergerQuotient`, `mergerConsistencyRate`,
  `mergerConsistencyRate_ultrametric`, `mergerConsistencyRate_offDiag_zero_iff`: descent of
  $\delta$ to the merger quotient $\mathscr{F} / {\sim}$ of any history family
  $\mathscr{F} \subseteq X^\infty$ and exact characterization of its off-diagonal zero locus as
  the marginal stratum $\sum_m b_m = \infty \land \Sigma_N = N^{o(1)}$.
* `CoarseGrainRel`, `coarseGrainRel_equivalence`, `coarseGrainBall`,
  `coarseGrainBall_eq_or_disjoint`, `coarseGrainSetoid`, `CoarseGrainQuotient`, `coarseGrainMap`:
  equivalence relations $\delta \le \theta$, partition into pairwise disjoint or identical closed
  $\delta$-balls, and nested quotient refinement maps for $\theta \le \theta'$.

## Source correspondence

* Section 5 and Corollary 5.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

/-!
## 3. Descent to the Merger Quotient and Coarse-Graining Filtration (Corollary 5.6)
-/

section Filtration

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace RecordFamily

variable (r : RecordFamily X H)

/-- Summable per-step defect ($\boldsymbol{\Omega} \sim \boldsymbol{\Theta}$) implies zero
consistency rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$. -/
theorem consistencyRate_eq_zero_of_mergerEquiv {Ω Θ : History X}
    (h : r.MergerEquiv Ω Θ) : r.consistencyRate Ω Θ = 0 :=
  convergenceExponent_eq_zero_of_summable (r.mergerEquiv_iff Ω Θ |>.mp h)

/-- Congruence of $\delta$ across merger equivalence classes. -/
theorem consistencyRate_wellDefined_on_merger {Ω₁ Ω₂ Θ₁ Θ₂ : History X}
    (hΩ : r.MergerEquiv Ω₁ Ω₂) (hΘ : r.MergerEquiv Θ₁ Θ₂) :
    r.consistencyRate Ω₁ Θ₁ = r.consistencyRate Ω₂ Θ₂ :=
  r.consistencyRate_congr
    (r.consistencyRate_eq_zero_of_mergerEquiv hΩ)
    (r.consistencyRate_eq_zero_of_mergerEquiv hΘ)

/-- Subpolynomial accumulated-defect characterization of zero consistency rate:
$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0 \iff
(\log^+ \Sigma_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})) / \log N \to 0$. -/
theorem consistencyRate_eq_zero_iff_tendsto_posLog (Ω Θ : History X) :
    r.consistencyRate Ω Θ = 0 ↔
      Tendsto (fun N : ℕ => posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun N => posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)
  have hrate : r.consistencyRate Ω Θ = Filter.limsup u atTop := by
    rw [r.consistencyRate_def,
      convergenceExponent_eq_limsup_posLog_partialSum
        (r.stepDefect_nonneg Ω Θ) ⟨1, r.stepDefect_le_one Ω Θ⟩]
    exact congrArg (fun f => Filter.limsup f atTop)
      (funext fun N => by dsimp [u]; rw [r.accumulatedDefect_def])
  have hlog_pos : ∀ {N : ℕ}, 2 ≤ N → 0 < Real.log (N : ℝ) := fun hN =>
    Real.log_pos (by exact_mod_cast hN)
  have hu_nonneg : ∀ᶠ N in atTop, 0 ≤ u N :=
    Filter.eventually_atTop.mpr
      ⟨2, fun _ hN => div_nonneg (posLog_nonneg _) (hlog_pos hN).le⟩
  have hu_bdd : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hsum_le : r.accumulatedDefect Ω Θ N ≤ (N : ℝ) := by
      rw [r.accumulatedDefect_def]
      exact le_trans (Finset.sum_le_sum fun m _ => r.stepDefect_le_one Ω Θ m) (by simp)
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num) hN
    exact (div_le_one (hlog_pos hN)).mpr
      (posLog_le_log_of_le (r.accumulatedDefect_nonneg Ω Θ N) hsum_le hN_ge_one)
  rw [hrate]
  refine ⟨fun hlim0 => Metric.tendsto_atTop.mpr fun ε hε => ?_, fun htend => htend.limsup_eq⟩
  have hev : ∀ᶠ N in atTop, u N < ε :=
    Filter.eventually_lt_of_limsup_lt (by rw [hlim0]; exact hε) hu_bdd
  rcases Filter.eventually_atTop.mp (hu_nonneg.and hev) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨h0, hlt⟩
  simpa [Real.dist_eq, abs_of_nonneg h0] using hlt

/-- Marginal-stratum characterization for a pair of histories:
$\neg (\boldsymbol{\Omega} \sim \boldsymbol{\Theta}) \land
\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$ holds iff
$\sum_m b_m = \infty$ and $(\log^+ \Sigma_N) / \log N \to 0$. -/
theorem marginalStratum_iff (Ω Θ : History X) :
    (¬ r.MergerEquiv Ω Θ ∧ r.consistencyRate Ω Θ = 0) ↔
      (¬ Summable (r.stepDefect Ω Θ) ∧
        Tendsto (fun N : ℕ => posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ))
          atTop (𝓝 0)) := by
  rw [r.mergerEquiv_iff, r.consistencyRate_eq_zero_iff_tendsto_posLog]

end RecordFamily

/-- Restriction of the merger `Setoid` `r.mergerSetoid` to an arbitrary family of histories
`F : Set (History X)` via `Setoid.comap Subtype.val`. -/
@[expose]
def familyMergerSetoid (r : RecordFamily X H) (F : Set (History X)) : Setoid F :=
  r.mergerSetoid.comap Subtype.val

/-- The merger quotient $\mathscr{F} / {\sim}$ of an arbitrary family of histories
`F : Set (History X)`. -/
abbrev FamilyMergerQuotient (r : RecordFamily X H) (F : Set (History X)) : Type _ :=
  Quotient (familyMergerSetoid r F)

/-- Descent of the consistency rate pseudo-ultrametric $\delta$ to the family merger quotient
$\mathscr{F} / {\sim}$. -/
noncomputable def mergerConsistencyRate (r : RecordFamily X H) (F : Set (History X)) :
    FamilyMergerQuotient r F → FamilyMergerQuotient r F → ℝ :=
  Quotient.lift₂ (fun a b : F => r.consistencyRate a.1 b.1) fun _ _ _ _ h₁ h₂ =>
    r.consistencyRate_wellDefined_on_merger h₁ h₂

@[simp]
theorem mergerConsistencyRate_mk (r : RecordFamily X H) (F : Set (History X)) (Ω Θ : F) :
    mergerConsistencyRate r F ⟦Ω⟧ ⟦Θ⟧ = r.consistencyRate Ω.1 Θ.1 := by
  rfl

@[simp]
theorem mergerConsistencyRate_self (r : RecordFamily X H) (F : Set (History X))
    (x : FamilyMergerQuotient r F) :
    mergerConsistencyRate r F x x = 0 := by
  induction x using Quotient.ind
  exact r.consistencyRate_self _

theorem mergerConsistencyRate_comm (r : RecordFamily X H) (F : Set (History X))
    (x y : FamilyMergerQuotient r F) :
    mergerConsistencyRate r F x y = mergerConsistencyRate r F y x := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact r.consistencyRate_comm _ _

theorem mergerConsistencyRate_nonneg (r : RecordFamily X H) (F : Set (History X))
    (x y : FamilyMergerQuotient r F) :
    0 ≤ mergerConsistencyRate r F x y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact r.consistencyRate_nonneg _ _

theorem mergerConsistencyRate_le_one (r : RecordFamily X H) (F : Set (History X))
    (x y : FamilyMergerQuotient r F) :
    mergerConsistencyRate r F x y ≤ 1 := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact r.consistencyRate_le_one _ _

theorem mergerConsistencyRate_mem_Icc (r : RecordFamily X H) (F : Set (History X))
    (x y : FamilyMergerQuotient r F) :
    mergerConsistencyRate r F x y ∈ Icc (0 : ℝ) 1 :=
  ⟨mergerConsistencyRate_nonneg r F x y, mergerConsistencyRate_le_one r F x y⟩

/-- Strong triangle inequality for the descended consistency rate on $\mathscr{F} / {\sim}$. -/
theorem mergerConsistencyRate_ultrametric (r : RecordFamily X H) (F : Set (History X))
    (x y z : FamilyMergerQuotient r F) :
    mergerConsistencyRate r F x z ≤
      max (mergerConsistencyRate r F x y) (mergerConsistencyRate r F y z) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  exact r.consistencyRate_ultrametric _ _ _

/-- On the merger quotient $\mathscr{F} / {\sim}$, the off-diagonal zero set
$[\boldsymbol{\Omega}] \neq [\boldsymbol{\Theta}] \land \delta([\boldsymbol{\Omega}],
[\boldsymbol{\Theta}]) = 0$ is precisely the marginal stratum
$\sum_m b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \infty \land
\Sigma_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = N^{o(1)}$. -/
theorem mergerConsistencyRate_offDiag_zero_iff (r : RecordFamily X H) (F : Set (History X))
    (Ω Θ : F) :
    ((⟦Ω⟧ : FamilyMergerQuotient r F) ≠ ⟦Θ⟧ ∧
        mergerConsistencyRate r F ⟦Ω⟧ ⟦Θ⟧ = 0) ↔
      (¬ Summable (r.stepDefect Ω.1 Θ.1) ∧
        Tendsto (fun N : ℕ => posLog (r.accumulatedDefect Ω.1 Θ.1 N) / Real.log (N : ℝ))
          atTop (𝓝 0)) := by
  have hquot : (⟦Ω⟧ : FamilyMergerQuotient r F) = ⟦Θ⟧ ↔ r.MergerEquiv Ω.1 Θ.1 :=
    Quotient.eq
  rw [ne_eq, hquot, mergerConsistencyRate_mk, r.marginalStratum_iff]

/-- The coarse-graining threshold relation $\delta(x, y) \le \theta$ on the merger quotient
$\mathscr{F} / {\sim}$. -/
@[expose]
def CoarseGrainRel (r : RecordFamily X H) (F : Set (History X)) (θ : ℝ)
    (x y : FamilyMergerQuotient r F) : Prop :=
  mergerConsistencyRate r F x y ≤ θ

theorem coarseGrainRel_iff (r : RecordFamily X H) (F : Set (History X)) (θ : ℝ)
    (x y : FamilyMergerQuotient r F) :
    CoarseGrainRel r F θ x y ↔ mergerConsistencyRate r F x y ≤ θ :=
  Iff.rfl

/-- Closed $\delta$-ball $\{y \in \mathscr{F} / {\sim} : \delta(x, y) \le \theta\}$ of radius
$\theta$ centered at $x$ in the merger quotient. -/
def coarseGrainBall (r : RecordFamily X H) (F : Set (History X)) (θ : ℝ)
    (x : FamilyMergerQuotient r F) : Set (FamilyMergerQuotient r F) :=
  {y | mergerConsistencyRate r F x y ≤ θ}

/-- For every $\theta \ge 0$ (in particular every $\theta \in [0, 1]$),
`CoarseGrainRel r F θ` ($\delta \le \theta$) is an equivalence relation on
$\mathscr{F} / {\sim}$. -/
theorem coarseGrainRel_equivalence (r : RecordFamily X H) (F : Set (History X)) {θ : ℝ}
    (hθ : 0 ≤ θ) : Equivalence (CoarseGrainRel r F θ) where
  refl x := by
    rw [coarseGrainRel_iff, mergerConsistencyRate_self]
    exact hθ
  symm {x y} h := by
    rw [coarseGrainRel_iff] at h ⊢
    rwa [mergerConsistencyRate_comm]
  trans {x y z} h₁ h₂ := by
    rw [coarseGrainRel_iff] at h₁ h₂ ⊢
    exact le_trans (mergerConsistencyRate_ultrametric r F x y z) (max_le h₁ h₂)

/-- At threshold $\theta = 1$, all merger classes in $\mathscr{F} / {\sim}$ belong to a single
coarse-graining class. -/
theorem coarseGrainRel_one (r : RecordFamily X H) (F : Set (History X))
    (x y : FamilyMergerQuotient r F) :
    CoarseGrainRel r F 1 x y :=
  mergerConsistencyRate_le_one r F x y

/-- Equivalence class under `CoarseGrainRel r F θ` coincides with the closed $\delta$-ball
`coarseGrainBall r F θ x`. -/
theorem coarseGrainClass_eq_ball (r : RecordFamily X H) (F : Set (History X)) (θ : ℝ)
    (x : FamilyMergerQuotient r F) :
    {y | CoarseGrainRel r F θ x y} = coarseGrainBall r F θ x := by
  rfl

/-- Ultrametric partition property of closed $\delta$-balls on $\mathscr{F} / {\sim}$: any two
closed balls of radius $\theta$ are either identical or disjoint. -/
theorem coarseGrainBall_eq_or_disjoint (r : RecordFamily X H) (F : Set (History X)) (θ : ℝ)
    (x y : FamilyMergerQuotient r F) :
    coarseGrainBall r F θ x = coarseGrainBall r F θ y ∨
      Disjoint (coarseGrainBall r F θ x) (coarseGrainBall r F θ y) := by
  by_cases hdisj : Disjoint (coarseGrainBall r F θ x) (coarseGrainBall r F θ y)
  · exact Or.inr hdisj
  · left
    obtain ⟨z, hxz, hyz⟩ := Set.not_disjoint_iff.mp hdisj
    change mergerConsistencyRate r F x z ≤ θ at hxz
    change mergerConsistencyRate r F y z ≤ θ at hyz
    ext w
    change mergerConsistencyRate r F x w ≤ θ ↔ mergerConsistencyRate r F y w ≤ θ
    constructor
    · intro hxw
      have hyx : mergerConsistencyRate r F y x ≤ θ := by
        calc
          mergerConsistencyRate r F y x
            ≤ max (mergerConsistencyRate r F y z) (mergerConsistencyRate r F z x) :=
              mergerConsistencyRate_ultrametric r F y z x
          _ ≤ θ := by
            rw [mergerConsistencyRate_comm r F z x]
            exact max_le hyz hxz
      exact le_trans (mergerConsistencyRate_ultrametric r F y x w) (max_le hyx hxw)
    · intro hyw
      have hxy : mergerConsistencyRate r F x y ≤ θ := by
        calc
          mergerConsistencyRate r F x y
            ≤ max (mergerConsistencyRate r F x z) (mergerConsistencyRate r F z y) :=
              mergerConsistencyRate_ultrametric r F x z y
          _ ≤ θ := by
            rw [mergerConsistencyRate_comm r F z y]
            exact max_le hxz hyz
      exact le_trans (mergerConsistencyRate_ultrametric r F x y w) (max_le hxy hyw)

/-- The `Setoid` on $\mathscr{F} / {\sim}$ induced by `CoarseGrainRel r F θ` for $\theta \ge 0$. -/
@[expose]
def coarseGrainSetoid (r : RecordFamily X H) (F : Set (History X)) {θ : ℝ} (hθ : 0 ≤ θ) :
    Setoid (FamilyMergerQuotient r F) :=
  ⟨CoarseGrainRel r F θ, coarseGrainRel_equivalence r F hθ⟩

/-- The level-$\theta$ coarse-grained quotient $(\mathscr{F} / {\sim}) / {\equiv_\theta}$ of
the family $\mathscr{F}$. -/
abbrev CoarseGrainQuotient (r : RecordFamily X H) (F : Set (History X)) {θ : ℝ} (hθ : 0 ≤ θ) :
    Type _ :=
  Quotient (coarseGrainSetoid r F hθ)

/-- Nested refinement of coarse-graining relations: $\theta \le \theta'$ implies that
`CoarseGrainRel r F θ` refines `CoarseGrainRel r F θ'`. -/
theorem coarseGrainRel_mono (r : RecordFamily X H) (F : Set (History X)) {θ θ' : ℝ}
    (hle : θ ≤ θ') {x y : FamilyMergerQuotient r F}
    (h : CoarseGrainRel r F θ x y) : CoarseGrainRel r F θ' x y :=
  le_trans h hle

/-- Monotonicity of closed $\delta$-balls under $\theta \le \theta'$. -/
theorem coarseGrainBall_mono (r : RecordFamily X H) (F : Set (History X)) {θ θ' : ℝ}
    (hle : θ ≤ θ') (x : FamilyMergerQuotient r F) :
    coarseGrainBall r F θ x ⊆ coarseGrainBall r F θ' x :=
  fun _ hy => le_trans hy hle

/-- Canonical surjective coarse-graining map from level $\theta$ to level $\theta'$ whenever
$0 \le \theta \le \theta'$. -/
def coarseGrainMap (r : RecordFamily X H) (F : Set (History X)) {θ θ' : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ θ') :
    CoarseGrainQuotient r F hθ → CoarseGrainQuotient r F (hθ.trans hle) :=
  Quotient.map id fun _ _ h => coarseGrainRel_mono r F hle h

@[simp]
theorem coarseGrainMap_mk (r : RecordFamily X H) (F : Set (History X)) {θ θ' : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ θ') (x : FamilyMergerQuotient r F) :
    coarseGrainMap r F hθ hle ⟦x⟧ = ⟦x⟧ := by
  rfl

theorem coarseGrainMap_surjective (r : RecordFamily X H) (F : Set (History X)) {θ θ' : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ θ') :
    Function.Surjective (coarseGrainMap r F hθ hle) := by
  intro z
  induction z using Quotient.ind with
  | _ x => exact ⟨⟦x⟧, rfl⟩

/-- Functoriality of the coarse-graining hierarchy across thresholds
$0 \le \theta_1 \le \theta_2 \le \theta_3$. -/
theorem coarseGrainMap_comp (r : RecordFamily X H) (F : Set (History X)) {θ₁ θ₂ θ₃ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂₃ : θ₂ ≤ θ₃)
    (z : CoarseGrainQuotient r F hθ₁) :
    coarseGrainMap r F (hθ₁.trans h₁₂) h₂₃ (coarseGrainMap r F hθ₁ h₁₂ z) =
      coarseGrainMap r F hθ₁ (h₁₂.trans h₂₃) z := by
  induction z using Quotient.ind
  rfl

end Filtration

end Papers.arxiv_2609_37375
