module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.PolicyDrift

/-!
# Actor Tracking Error Bounds (Lemma 2 and Corollary 1)

Formalization of Lemma 2 and Corollary 1 for *An analysis of Mirror-Descent Soft Actor-Critic*
(`arXiv:2609.35466v1`):

* `actorTrackingConst` ($C_1$, independent of $\lambda, h, n, w_0$) and
  `gibbsTrackingConst` ($C_{\mathrm{G}}$, independent of $\lambda, h, n, w_0$).
* `lemma_actor_tracking`:
  $\frac{1}{n} \sum_{k=0}^{n-1} (J_k(w^k, \pi^k) - J_k(w_*^k, \pi^k))^{1/2} \le
  C_1 \left(\frac{1}{hn} + \frac{\lambda}{h^2}\right)^{1/4}$.
* `gibbs_actor_tracking`:
  $\frac{1}{n} \sum_{k=1}^{n-1} (J_k(w^k, \pi_{\mathrm{G}}^k) -
  J_k(w_{\mathrm{G},*}^k, \pi_{\mathrm{G}}^k))^{1/2} \le
  C_{\mathrm{G}} \left(\frac{1}{hn} + \frac{1}{h^2}\left(\frac{1}{\tau} + \chi\lambda\right)
  \right)^{1/4}$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 5 (`\label{lemma:actor_tracking}`, L459–495).
  * Appendix G (`\label{sec:proof_of_actor_tracking}`, L1536–1890; L1939–2058).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

/-! ### Tracking constants $C_1$ and $C_{\mathrm{G}}$ -/

/-- Mirror-descent actor tracking constant $C_1$ (`\label{lemma:actor_tracking}`,
`main_arxiv.tex` L1790–1888), depending only on `(mdp, x, ρ, σ, R, χ, QMax, QHat)` and
independent of $\lambda, h, n, w_0$. -/
def actorTrackingConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  let κ := actorStrongConvexConst mdp x ρ σ R QHat
  let L := actorSmoothConst mdp QHat
  let C₃ := √(actorGradBound σ mdp QMax + L * R)
  let C_init := 8 * R ^ 2 / κ
  let C_track := 4 * mirrorDriftConst mdp x ρ σ R χ QMax QHat / κ ^ 2
  C₃ * (max C_init C_track) ^ ((1 : ℝ) / 4)

theorem actorTrackingConst_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R χ QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    actorTrackingConst mdp x ρ σ R χ QMax QHat =
      √(actorGradBound σ mdp QMax + actorSmoothConst mdp QHat * R) *
        (max (8 * R ^ 2 / actorStrongConvexConst mdp x ρ σ R QHat)
          (4 * mirrorDriftConst mdp x ρ σ R χ QMax QHat /
            (actorStrongConvexConst mdp x ρ σ R QHat) ^ 2)) ^ ((1 : ℝ) / 4) := by
  rfl

theorem actorTrackingConst_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) (σ : Fin M → ℝ) (R χ QMax : ℝ)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau) :
    0 ≤ actorTrackingConst mdp x ρ σ R χ QMax QHat := by
  have hκ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  rw [actorTrackingConst_def]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (le_max_of_le_left (div_nonneg (by positivity) hκ.le)) _)

/-- Gibbs-target actor tracking constant $C_{\mathrm{G}}$ (`\label{cor:gibbs_actor_tracking}`,
`main_arxiv.tex` Eq. (2048)–(2055)), depending only on `(mdp, x, ρ, σ, R, QMax, QHat)` and
independent of $\lambda, h, n, w_0$. -/
def gibbsTrackingConst {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  let κ := actorStrongConvexConst mdp x ρ σ R QHat
  let L := actorSmoothConst mdp QHat
  let C₃ := √(actorGradBound σ mdp QMax + L * R)
  let C_init := 8 * R ^ 2 / κ
  let C_track := 4 * gibbsDriftConst mdp x ρ σ R QMax QHat / κ ^ 2
  C₃ * (max C_init C_track) ^ ((1 : ℝ) / 4)

theorem gibbsTrackingConst_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S)
    (σ : Fin M → ℝ) (R QMax : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    gibbsTrackingConst mdp x ρ σ R QMax QHat =
      √(actorGradBound σ mdp QMax + actorSmoothConst mdp QHat * R) *
        (max (8 * R ^ 2 / actorStrongConvexConst mdp x ρ σ R QHat)
          (4 * gibbsDriftConst mdp x ρ σ R QMax QHat /
            (actorStrongConvexConst mdp x ρ σ R QHat) ^ 2)) ^ ((1 : ℝ) / 4) := by
  rfl

theorem gibbsTrackingConst_nonneg {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (ρ : Measure S)
    (hpos : HasPosFeatureEigenvalue x ρ) (σ : Fin M → ℝ) (R QMax : ℝ)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hcurv : criticCurvatureSup QHat / 2 < mdp.tau) :
    0 ≤ gibbsTrackingConst mdp x ρ σ R QMax QHat := by
  have hκ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  rw [gibbsTrackingConst_def]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (le_max_of_le_left (div_nonneg (by positivity) hκ.le)) _)

/-! ### Shared tracking recursion, averaging, and fourth-root Cauchy–Schwarz helpers -/

private lemma step_mul_actorSmoothConst_lt_one {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) [Nonempty S] {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) {h : ℝ}
    (hh_lt : h < mdp.tau / (2 * mdp.tau + criticCurvatureSup QHat)) :
    h * actorSmoothConst mdp QHat < 1 := by
  have hR_nn : 0 ≤ criticCurvatureSup QHat := criticCurvatureSup_nonneg hbdd
  have hden : 0 < 2 * mdp.tau + criticCurvatureSup QHat := by linarith [mdp.tau_pos]
  have hmul : h * (2 * mdp.tau + criticCurvatureSup QHat) < mdp.tau := (lt_div_iff₀ hden).mp hh_lt
  rw [actorSmoothConst_def]
  calc h * (2 + criticCurvatureSup QHat / mdp.tau)
      = (h * (2 * mdp.tau + criticCurvatureSup QHat)) / mdp.tau := by
        field_simp [mdp.tau_pos.ne']
    _ < mdp.tau / mdp.tau := div_lt_div_of_pos_right hmul mdp.tau_pos
    _ = 1 := div_self mdp.tau_pos.ne'

private lemma norm_sub_sq_young {E : Type*} [NormedAddCommGroup E] (u v : E) {δ : ℝ}
    (hδ : 0 < δ) :
    ‖u - v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  have halg : (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
      (δ * ‖u‖ - ‖v‖) ^ 2 / δ := by
    field_simp [hδ.ne']
    ring
  have hnonneg : 0 ≤ (δ * ‖u‖ - ‖v‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  linarith

private lemma tracking_young_step {d : ℕ} {h κ Δ : ℝ} (hr_pos : 0 < h * κ)
    (hr_lt : h * κ < 1)
    {wNext wCurr wStarNext wStarCurr : EuclideanSpace ℝ (Fin d)}
    (hcontr : ‖wNext - wStarNext‖ ^ 2 ≤ (1 - h * κ) * ‖wCurr - wStarNext‖ ^ 2)
    (hdrift : ‖wStarNext - wStarCurr‖ ^ 2 ≤ Δ) :
    ‖wNext - wStarNext‖ ^ 2 ≤
      (1 - h * κ / 2) * ‖wCurr - wStarCurr‖ ^ 2 + 2 * Δ / (h * κ) := by
  set r := h * κ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  set δ := r / (2 * (1 - r))
  have hδ : 0 < δ := div_pos hr_pos (by linarith)
  have hsplit : wCurr - wStarNext = (wCurr - wStarCurr) - (wStarNext - wStarCurr) := by abel
  have hy := norm_sub_sq_young (wCurr - wStarCurr) (wStarNext - wStarCurr) hδ
  rw [← hsplit] at hy
  have h1 : (1 - r) * (1 + δ) = 1 - r / 2 := by
    dsimp only [δ]
    field_simp [h1mr.ne']
    ring
  have h2 : (1 - r) * (1 + δ⁻¹) ≤ 2 / r := by
    dsimp only [δ]
    have hcalc : (1 - r) * (1 + (r / (2 * (1 - r)))⁻¹) = (1 - r) * (2 - r) / r := by
      field_simp [h1mr.ne', hr_pos.ne']
      ring
    rw [hcalc]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    nlinarith
  have hmul : (1 - r) * ‖wCurr - wStarNext‖ ^ 2 ≤
      (1 - r) * ((1 + δ) * ‖wCurr - wStarCurr‖ ^ 2 + (1 + δ⁻¹) * ‖wStarNext - wStarCurr‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hy h1mr.le
  calc ‖wNext - wStarNext‖ ^ 2
      ≤ (1 - r) * ‖wCurr - wStarNext‖ ^ 2 := hcontr
    _ ≤ (1 - r) * (1 + δ) * ‖wCurr - wStarCurr‖ ^ 2 +
          (1 - r) * (1 + δ⁻¹) * ‖wStarNext - wStarCurr‖ ^ 2 := by
        linarith
    _ ≤ (1 - r / 2) * ‖wCurr - wStarCurr‖ ^ 2 + (2 / r) * Δ := by
        rw [h1]
        exact add_le_add le_rfl (mul_le_mul h2 hdrift (sq_nonneg _) (by positivity))
    _ = (1 - h * κ / 2) * ‖wCurr - wStarCurr‖ ^ 2 + 2 * Δ / (h * κ) := by
        ring

private lemma geom_rec_bound {r C₀ Δ : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1)
    (hΔ : 0 ≤ Δ) {e : ℕ → ℝ} (he₀ : e 0 ≤ C₀)
    (hrec : ∀ k, e (k + 1) ≤ (1 - r / 2) * e k + 2 * Δ / r) (k : ℕ) :
    e k ≤ (1 - r / 2) ^ k * C₀ + 4 * Δ / r ^ 2 := by
  have hq₀ : 0 ≤ 1 - r / 2 := by linarith
  induction k with
  | zero =>
      simpa using add_le_add he₀ (div_nonneg (mul_nonneg (by norm_num) hΔ) (sq_nonneg r))
  | succ k ih =>
      have h1 : (1 - r / 2) * e k ≤ (1 - r / 2) * ((1 - r / 2) ^ k * C₀ + 4 * Δ / r ^ 2) :=
        mul_le_mul_of_nonneg_left ih hq₀
      have h2 : (1 - r / 2) * (4 * Δ / r ^ 2) + 2 * Δ / r = 4 * Δ / r ^ 2 := by
        field_simp [hr_pos.ne']
        ring
      calc e (k + 1)
          ≤ (1 - r / 2) * e k + 2 * Δ / r := hrec k
        _ ≤ (1 - r / 2) * ((1 - r / 2) ^ k * C₀ + 4 * Δ / r ^ 2) + 2 * Δ / r := by linarith
        _ = (1 - r / 2) ^ (k + 1) * C₀ + ((1 - r / 2) * (4 * Δ / r ^ 2) + 2 * Δ / r) := by
            rw [pow_succ']
            ring
        _ = (1 - r / 2) ^ (k + 1) * C₀ + 4 * Δ / r ^ 2 := by rw [h2]

private lemma avg_geom_rec_bound {h κ C₀ Δ : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hhr : h * κ < 1)
    (hC₀ : 0 ≤ C₀) (hΔ : 0 ≤ Δ) {e : ℕ → ℝ} (he₀ : e 0 ≤ C₀)
    (hrec : ∀ k, e (k + 1) ≤ (1 - h * κ / 2) * e k + 2 * Δ / (h * κ))
    {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, e k ≤
      (h * (n : ℝ))⁻¹ * (2 * C₀ / κ) + (h ^ 2)⁻¹ * (4 * Δ / κ ^ 2) := by
  have hr_pos : 0 < h * κ := mul_pos hh hκ
  set q := 1 - h * κ / 2
  have hq₀ : 0 ≤ q := by dsimp only [q]; linarith
  have hq₁ : q < 1 := by dsimp only [q]; linarith
  have hgeom : ∑ k ∈ Finset.range m, q ^ k ≤ 2 / (h * κ) := by
    have hmul : (∑ k ∈ Finset.range m, q ^ k) * (1 - q) = 1 - q ^ m := geom_sum_mul_neg q m
    have h1mq : 1 - q = h * κ / 2 := by dsimp only [q]; ring
    rw [h1mq] at hmul
    have hle1 : (∑ k ∈ Finset.range m, q ^ k) * (h * κ / 2) ≤ 1 := by
      linarith [pow_nonneg hq₀ m]
    have hdiv := (le_div_iff₀ (half_pos hr_pos)).mpr hle1
    rwa [div_div_eq_mul_div, one_mul] at hdiv
  have hsum_le : ∑ k ∈ Finset.range m, e k ≤
      (2 / (h * κ)) * C₀ + (n : ℝ) * (4 * Δ / (h * κ) ^ 2) := by
    calc ∑ k ∈ Finset.range m, e k
        ≤ ∑ k ∈ Finset.range m, (q ^ k * C₀ + 4 * Δ / (h * κ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ geom_rec_bound hr_pos hhr hΔ he₀ hrec k
      _ = (∑ k ∈ Finset.range m, q ^ k) * C₀ + (m : ℝ) * (4 * Δ / (h * κ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (2 / (h * κ)) * C₀ + (n : ℝ) * (4 * Δ / (h * κ) ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hgeom hC₀) ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
  have hh_ne : h ≠ 0 := hh.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, e k
      ≤ (n : ℝ)⁻¹ * ((2 / (h * κ)) * C₀ + (n : ℝ) * (4 * Δ / (h * κ) ^ 2)) := hdiv
    _ = (h * (n : ℝ))⁻¹ * (2 * C₀ / κ) + (h ^ 2)⁻¹ * (4 * Δ / κ ^ 2) := by
        field_simp [hh_ne, hκ_ne, hn_ne]

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

private lemma avg_sqrt_subopt_le_tracking {s : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hs_card : s.card ≤ n) {C₃sq C_init C_track A B : ℝ}
    (hC₃ : 0 ≤ C₃sq) (hCi : 0 ≤ C_init) (hCt : 0 ≤ C_track) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g r : ℕ → ℝ} (hg : ∀ k ∈ s, 0 ≤ g k ∧ g k ≤ C₃sq * r k) (hr : ∀ k ∈ s, 0 ≤ r k)
    (hr2 : (n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2 ≤ A * C_init + B * C_track) :
    (n : ℝ)⁻¹ * ∑ k ∈ s, √(g k) ≤
      √C₃sq * (max C_init C_track) ^ ((1 : ℝ) / 4) * (A + B) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscard : (s.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_card
  have hsum_r_nn : 0 ≤ ∑ k ∈ s, r k := Finset.sum_nonneg hr
  have hsum_r2_nn : 0 ≤ ∑ k ∈ s, r k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (r k)
  have hcs1 : (∑ k ∈ s, √(r k)) ^ 2 ≤ (n : ℝ) * ∑ k ∈ s, r k := by
    calc (∑ k ∈ s, √(r k)) ^ 2
        ≤ (s.card : ℝ) * ∑ k ∈ s, (√(r k)) ^ 2 := sq_sum_le_card_mul_sum_sq_real s _
      _ = (s.card : ℝ) * ∑ k ∈ s, r k := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hr k hk)
      _ ≤ (n : ℝ) * ∑ k ∈ s, r k := mul_le_mul_of_nonneg_right hscard hsum_r_nn
  have hcs2 : (∑ k ∈ s, r k) ^ 2 ≤ (n : ℝ) * ∑ k ∈ s, r k ^ 2 :=
    (sq_sum_le_card_mul_sum_sq_real s r).trans (mul_le_mul_of_nonneg_right hscard hsum_r2_nn)
  have hpow4 : ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) ^ 4 ≤ (n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2 := by
    have h4 : (∑ k ∈ s, √(r k)) ^ 4 ≤ (n : ℝ) ^ 3 * ∑ k ∈ s, r k ^ 2 := by
      calc (∑ k ∈ s, √(r k)) ^ 4
          = ((∑ k ∈ s, √(r k)) ^ 2) ^ 2 := by ring
        _ ≤ ((n : ℝ) * ∑ k ∈ s, r k) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (n : ℝ) ^ 2 * (∑ k ∈ s, r k) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * ∑ k ∈ s, r k ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (n : ℝ) ^ 3 * ∑ k ∈ s, r k ^ 2 := by ring
    have hdiv := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ((n : ℝ) ^ 4)⁻¹)
    calc ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) ^ 4
        = ((n : ℝ) ^ 4)⁻¹ * (∑ k ∈ s, √(r k)) ^ 4 := by ring
      _ ≤ ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ) ^ 3 * ∑ k ∈ s, r k ^ 2) := hdiv
      _ = (n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2 := by field_simp [hn_pos.ne']
  have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ s, √(r k) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _)
  have hrpow_r : (n : ℝ)⁻¹ * ∑ k ∈ s, √(r k) ≤
      ((n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2) ^ ((1 : ℝ) / 4) := by
    have h14 := Real.rpow_le_rpow (pow_nonneg havg_nn 4) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) 4, ← Real.rpow_mul havg_nn,
      Nat.cast_ofNat] at h14
    norm_num at h14
    exact h14
  have hmax : A * C_init + B * C_track ≤ (max C_init C_track) * (A + B) := by
    have h1 := le_max_left C_init C_track
    have h2 := le_max_right C_init C_track
    nlinarith
  have hrpow_max : ((n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2) ^ ((1 : ℝ) / 4) ≤
      (max C_init C_track) ^ ((1 : ℝ) / 4) * (A + B) ^ ((1 : ℝ) / 4) := by
    have hmax_nn : 0 ≤ max C_init C_track := le_max_of_le_left hCi
    have hAB_nn : 0 ≤ A + B := add_nonneg hA hB
    calc ((n : ℝ)⁻¹ * ∑ k ∈ s, r k ^ 2) ^ ((1 : ℝ) / 4)
        ≤ (A * C_init + B * C_track) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_r2_nn) hr2 (by norm_num)
      _ ≤ ((max C_init C_track) * (A + B)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (add_nonneg (mul_nonneg hA hCi) (mul_nonneg hB hCt)) hmax (by norm_num)
      _ = (max C_init C_track) ^ ((1 : ℝ) / 4) * (A + B) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow hmax_nn hAB_nn
  have hg_sum : ∑ k ∈ s, √(g k) ≤ √C₃sq * ∑ k ∈ s, √(r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Real.sqrt_mul hC₃]
    exact Real.sqrt_le_sqrt (hg k hk).2
  have hg_avg : (n : ℝ)⁻¹ * ∑ k ∈ s, √(g k) ≤ √C₃sq * ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) := by
    calc (n : ℝ)⁻¹ * ∑ k ∈ s, √(g k)
        ≤ (n : ℝ)⁻¹ * (√C₃sq * ∑ k ∈ s, √(r k)) :=
          mul_le_mul_of_nonneg_left hg_sum (inv_nonneg.mpr hn_pos.le)
      _ = √C₃sq * ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) := by ring
  calc (n : ℝ)⁻¹ * ∑ k ∈ s, √(g k)
      ≤ √C₃sq * ((n : ℝ)⁻¹ * ∑ k ∈ s, √(r k)) := hg_avg
    _ ≤ √C₃sq * ((max C_init C_track) ^ ((1 : ℝ) / 4) * (A + B) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (hrpow_r.trans hrpow_max) (Real.sqrt_nonneg _)
    _ = √C₃sq * (max C_init C_track) ^ ((1 : ℝ) / 4) * (A + B) ^ ((1 : ℝ) / 4) := by ring

private lemma sum_Ico_one_eq_sum_range_pred {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, f k = ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Ico] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Nat.sub_add_cancel hk.1]

/-! ### Lemma 2 (`lemma:actor_tracking`) and Corollary 1 (`cor:gibbs_actor_tracking`) -/

/-- **Lemma 2 (`\label{lemma:actor_tracking}`, `main_arxiv.tex` L459–476, L1536–1890)**:
under Assumptions 1 and 3, the curvature condition $\frac{R_{\widehat{Q}}}{2} < \tau$, and step
size $0 < h < \frac{\tau}{2\tau + R_{\widehat{Q}}}$, for every $n \ge 1$ the mirror-descent
actor iterates satisfy
$$\frac{1}{n}\sum_{k=0}^{n-1}\bigl(J_k(w^k, \pi^k) - J_k(w_*^k, \pi^k)\bigr)^{1/2} \le
  C_1 \left(\frac{1}{hn} + \frac{\lambda}{h^2}\right)^{1/4}$$
with $C_1 = \mathrm{actorTrackingConst}$ independent of $\lambda, h, n, w_0$. -/
theorem lemma_actor_tracking {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ paramBall d R) {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1)
    {h : ℝ} (hh₀ : 0 < h) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hpos : HasPosFeatureEigenvalue x ρ)
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a))) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (hh_lt : h < mdp.tau / (2 * mdp.tau + criticCurvatureSup QHat))
    {n : ℕ} (hn : 1 ≤ n) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wSeq := fun k ↦ actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let wStar := fun k ↦ actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let ρSeq := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let πSeq := mirrorTarget mdp lam QHat
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        √(actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k)) ≤
      actorTrackingConst mdp x ρ σ R χ QMax QHat *
        (1 / (h * (n : ℝ)) + lam / h ^ 2) ^ ((1 : ℝ) / 4) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  have hR : 0 ≤ R := (norm_nonneg w₀).trans (mem_closedBall_zero_iff.mp hw₀)
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left mdp.tau_pos).mp hlam_pos
  have hχ : 0 ≤ χ := nonneg_of_mul_nonneg_left hχ₀ hlam
  set κ := actorStrongConvexConst mdp x ρ σ R QHat
  set L := actorSmoothConst mdp QHat
  have hκ_pos : 0 < κ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  have hκL : κ ≤ L := actorStrongConvexConst_le_actorSmoothConst mdp hx ρ σ R hbdd hcurv
  have hhL : h * L < 1 := step_mul_actorSmoothConst_lt_one mdp hbdd hh_lt
  have hhr_pos : 0 < h * κ := mul_pos hh₀ hκ_pos
  have hhr_lt : h * κ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hκL hh₀.le) hhL
  let wSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    actorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let wStar : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    actorMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let ρSeq : ℕ → Measure S := fun k ↦ replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let πSeq : ℕ → Kernel S (ActionSpace M) := mirrorTarget mdp lam QHat
  have hwSeq_mem : ∀ k, wSeq k ∈ paramBall d R := fun k ↦ by
    dsimp only [wSeq]
    rw [actorIter_def]
    exact projectedSACState_fst_mem_paramBall mdp x hx_meas σ hR χ lam h ρ hw₀ πSeq k
  have hwStar_mem_min : ∀ k, wStar k ∈ paramBall d R ∧
      IsMinOn (fun w ↦ actorObjective x hx_meas σ (ρSeq k) w (πSeq k)) (paramBall d R)
        (wStar k) := fun k ↦
    actorMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat k
  have hprob : ∀ k, IsProbabilityMeasure (ρSeq k) := fun k ↦
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat k
  set Cdrift := mirrorDriftConst mdp x ρ σ R χ QMax QHat
  have hCdrift_nn : 0 ≤ Cdrift :=
    mirrorDriftConst_nonneg mdp ρ hpos hσ hR hχ hQMax hcurv
  have he₀ : ‖wSeq 0 - wStar 0‖ ^ 2 ≤ 4 * R ^ 2 := by
    have h1 : ‖wSeq 0‖ ≤ R := mem_closedBall_zero_iff.mp (hwSeq_mem 0)
    have h2 : ‖wStar 0‖ ≤ R := mem_closedBall_zero_iff.mp (hwStar_mem_min 0).1
    have hnorm : ‖wSeq 0 - wStar 0‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    calc ‖wSeq 0 - wStar 0‖ ^ 2
        ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 4 * R ^ 2 := by ring
  have hrec : ∀ k, ‖wSeq (k + 1) - wStar (k + 1)‖ ^ 2 ≤
      (1 - h * κ / 2) * ‖wSeq k - wStar k‖ ^ 2 + 2 * (Cdrift * lam) / (h * κ) := by
    intro k
    let _ := hprob (k + 1)
    have hdiff := differentiable_actorObjective_mirrorTarget mdp hx hσ (ρSeq (k + 1)) lam QHat
      (k + 1)
    have hcoco := cocoerciveOn_actorObjective_mirrorTarget mdp hx hσ R hχ₀ hχ₁ h ρ hpos w₀
      hlam_pos hlam_lt hC2 hbdd hcurv (k + 1) (hwSeq_mem k) (hwStar_mem_min (k + 1)).1
    have hcontr : ‖wSeq (k + 1) - wStar (k + 1)‖ ^ 2 ≤
        (1 - h * κ) * ‖wSeq k - wStar (k + 1)‖ ^ 2 := by
      have hw_eq : wSeq (k + 1) = TauCeti.projClosedBall 0 R (wSeq k - h • gradient
          (fun w ↦ actorObjective x hx_meas σ (ρSeq (k + 1)) w (πSeq (k + 1))) (wSeq k)) := by
        dsimp only [wSeq, ρSeq, πSeq]
        rw [actorIter_def, actorIter_def, replayIter_def, projectedSACState_succ_fst]
      rw [hw_eq]
      exact sq_norm_projClosedBall_grad_step_sub_le hR hκ_pos hκL hh₀ hhL hdiff
        (hwStar_mem_min (k + 1)).1 (hwStar_mem_min (k + 1)).2 hcoco
    have hdrift : ‖wStar (k + 1) - wStar k‖ ^ 2 ≤ Cdrift * lam :=
      lemma_policy_drift mdp hx hσ hR hχ₀ hχ₁ h ρ hpos w₀ hlam_pos hlam_lt hQMax hC2 hQ hbdd
        hcurv k
    exact tracking_young_step hhr_pos hhr_lt hcontr hdrift
  have havg_sq := avg_geom_rec_bound (e := fun k ↦ ‖wSeq k - wStar k‖ ^ 2) hh₀ hκ_pos hhr_lt
    (by positivity : 0 ≤ 4 * R ^ 2) (mul_nonneg hCdrift_nn hlam.le) he₀ hrec le_rfl hn
  have havg_re :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖wSeq k - wStar k‖ ^ 2 ≤
        (1 / (h * (n : ℝ))) * (8 * R ^ 2 / κ) +
          (lam / h ^ 2) * (4 * Cdrift / κ ^ 2) := by
    refine havg_sq.trans_eq ?_
    ring
  set Cgrad := actorGradBound σ mdp QMax
  have hsub : ∀ k ∈ Finset.range n,
      0 ≤ actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k) ∧
        actorObjective x hx_meas σ (ρSeq k) (wSeq k) (πSeq k) -
            actorObjective x hx_meas σ (ρSeq k) (wStar k) (πSeq k) ≤
          (Cgrad + L * R) * ‖wSeq k - wStar k‖ := by
    intro k _
    let _ := hprob k
    refine ⟨sub_nonneg.mpr ((hwStar_mem_min k).2 (hwSeq_mem k)), ?_⟩
    have hsmooth := hasLipschitzGrad_actorObjective_mirrorTarget mdp hx hσ R hχ₀ hχ₁ h ρ w₀
      hlam_pos hlam_lt hC2 hbdd hcurv k
    have hgrad := norm_gradient_actorObjective_mirrorTarget_le mdp hx hσ (ρSeq k) hlam hlam_lt.le
      hQMax QHat hQ k (wStar k)
    exact sub_le_gradBound_add_mul_norm_of_hasLipschitzGrad hsmooth (hwSeq_mem k)
      (hwStar_mem_min k).1 hgrad
  have hC3_nn : 0 ≤ Cgrad + L * R := add_nonneg (actorGradBound_nonneg hσ mdp hQMax)
    (mul_nonneg (actorSmoothConst_pos mdp hbdd).le hR)
  have hCi_nn : 0 ≤ 8 * R ^ 2 / κ := div_nonneg (by positivity) hκ_pos.le
  have hCt_nn : 0 ≤ 4 * Cdrift / κ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hCdrift_nn) (sq_nonneg _)
  have hfinal := avg_sqrt_subopt_le_tracking hn (by simp) hC3_nn hCi_nn hCt_nn
    (by positivity : 0 ≤ 1 / (h * (n : ℝ))) (by positivity : 0 ≤ lam / h ^ 2)
    hsub (fun k _ ↦ norm_nonneg _) havg_re
  simpa only [actorTrackingConst_def] using hfinal

/-- **Corollary 1 (`\label{cor:gibbs_actor_tracking}`, `main_arxiv.tex` L485–493, L1939–2058)**:
under Assumptions 1 and 3, the curvature condition $\frac{R_{\widehat{Q}}}{2} < \tau$, and step
size $0 < h < \frac{\tau}{2\tau + R_{\widehat{Q}}}$, for every $n \ge 1$ the classical
Gibbs-target actor iterates satisfy
$$\frac{1}{n}\sum_{k=1}^{n-1}\bigl(J_k(w_{\mathrm{G}}^k, \pi_{\mathrm{G}}^k) -
  J_k(w_{\mathrm{G},*}^k, \pi_{\mathrm{G}}^k)\bigr)^{1/2} \le
  C_{\mathrm{G}} \left(\frac{1}{hn} + \frac{1}{h^2}\left(\frac{1}{\tau} +
  \chi\lambda\right)\right)^{1/4}$$
with $C_{\mathrm{G}} = \mathrm{gibbsTrackingConst}$ independent of $\lambda, h, n, w_0$. -/
theorem gibbs_actor_tracking {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} (hR : 0 ≤ R)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1)
    {h : ℝ} (hh₀ : 0 < h) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hpos : HasPosFeatureEigenvalue x ρ) (w₀ : EuclideanSpace ℝ (Fin d))
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a))) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (hh_lt : h < mdp.tau / (2 * mdp.tau + criticCurvatureSup QHat))
    {n : ℕ} (hn : 1 ≤ n) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let wGSeq := fun k ↦ gibbsActorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let wGStar := fun k ↦ gibbsMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let ρSeq := fun k ↦ gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
    let πSeq := gibbsTarget mdp QHat
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
        √(actorObjective x hx_meas σ (ρSeq k) (wGSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wGStar k) (πSeq k)) ≤
      gibbsTrackingConst mdp x ρ σ R QMax QHat *
        (1 / (h * (n : ℝ)) + 1 / h ^ 2 * (mdp.tau⁻¹ + χ * lam)) ^ ((1 : ℝ) / 4) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  set κ := actorStrongConvexConst mdp x ρ σ R QHat
  set L := actorSmoothConst mdp QHat
  have hκ_pos : 0 < κ := actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos
  have hκL : κ ≤ L := actorStrongConvexConst_le_actorSmoothConst mdp hx ρ σ R hbdd hcurv
  have hhL : h * L < 1 := step_mul_actorSmoothConst_lt_one mdp hbdd hh_lt
  have hhr_pos : 0 < h * κ := mul_pos hh₀ hκ_pos
  have hhr_lt : h * κ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hκL hh₀.le) hhL
  let wGSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    gibbsActorIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let wGStar : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    gibbsMinimizer mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let ρSeq : ℕ → Measure S := fun k ↦ gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat k
  let πSeq : ℕ → Kernel S (ActionSpace M) := gibbsTarget mdp QHat
  have hwGSeq_mem_succ : ∀ k, wGSeq (k + 1) ∈ paramBall d R := fun k ↦ by
    dsimp only [wGSeq]
    rw [gibbsActorIter_def, projectedSACState_succ_fst]
    exact TauCeti.mem_closedBall_projClosedBall hR _
  have hwGStar_mem_min : ∀ k, wGStar k ∈ paramBall d R ∧
      IsMinOn (fun w ↦ actorObjective x hx_meas σ (ρSeq k) w (πSeq k)) (paramBall d R)
        (wGStar k) := fun k ↦
    gibbsMinimizer_mem_and_isMinOn mdp hx hσ hR hχ₀ hχ₁ h ρ w₀ QHat k
  have hprob : ∀ k, IsProbabilityMeasure (ρSeq k) := fun k ↦
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat k
  set CdriftG := gibbsDriftConst mdp x ρ σ R QMax QHat
  have hCdriftG_nn : 0 ≤ CdriftG :=
    gibbsDriftConst_nonneg mdp ρ hpos σ R hQMax hcurv
  have hΔ_nn : 0 ≤ CdriftG * (mdp.tau⁻¹ + χ * lam) :=
    mul_nonneg hCdriftG_nn (add_nonneg (inv_nonneg.mpr mdp.tau_pos.le) hχ₀)
  let e : ℕ → ℝ := fun j ↦ ‖wGSeq (j + 1) - wGStar (j + 1)‖ ^ 2
  have he₀ : e 0 ≤ 4 * R ^ 2 := by
    dsimp only [e]
    have h1 : ‖wGSeq 1‖ ≤ R := mem_closedBall_zero_iff.mp (hwGSeq_mem_succ 0)
    have h2 : ‖wGStar 1‖ ≤ R := mem_closedBall_zero_iff.mp (hwGStar_mem_min 1).1
    have hnorm : ‖wGSeq 1 - wGStar 1‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    calc ‖wGSeq 1 - wGStar 1‖ ^ 2
        ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 4 * R ^ 2 := by ring
  have hrec : ∀ j, e (j + 1) ≤
      (1 - h * κ / 2) * e j + 2 * (CdriftG * (mdp.tau⁻¹ + χ * lam)) / (h * κ) := by
    intro j
    dsimp only [e]
    let _ := hprob (j + 2)
    have hdiff := differentiable_actorObjective_gibbsTarget mdp hx hσ (ρSeq (j + 2)) QHat (j + 2)
    have hcoco := cocoerciveOn_actorObjective_gibbsTarget mdp hx hσ R hχ₀ hχ₁ h ρ hpos w₀
      hC2 hbdd hcurv (j + 2) (hwGSeq_mem_succ j) (hwGStar_mem_min (j + 2)).1
    have hcontr : ‖wGSeq (j + 2) - wGStar (j + 2)‖ ^ 2 ≤
        (1 - h * κ) * ‖wGSeq (j + 1) - wGStar (j + 2)‖ ^ 2 := by
      have hw_eq : wGSeq (j + 2) = TauCeti.projClosedBall 0 R (wGSeq (j + 1) - h • gradient
          (fun w ↦ actorObjective x hx_meas σ (ρSeq (j + 2)) w (πSeq (j + 2)))
          (wGSeq (j + 1))) := by
        dsimp only [wGSeq, ρSeq, πSeq]
        rw [gibbsActorIter_def, gibbsActorIter_def, gibbsReplayIter_def, projectedSACState_succ_fst]
      rw [hw_eq]
      exact sq_norm_projClosedBall_grad_step_sub_le hR hκ_pos hκL hh₀ hhL hdiff
        (hwGStar_mem_min (j + 2)).1 (hwGStar_mem_min (j + 2)).2 hcoco
    have hdrift : ‖wGStar (j + 2) - wGStar (j + 1)‖ ^ 2 ≤ CdriftG * (mdp.tau⁻¹ + χ * lam) :=
      gibbs_policy_drift mdp hx hσ hR hχ₀ hχ₁ h ρ hpos w₀ hQMax hC2 hQ hbdd hcurv (j + 1)
    exact tracking_young_step hhr_pos hhr_lt hcontr hdrift
  have havg_sq := avg_geom_rec_bound hh₀ hκ_pos hhr_lt (by positivity : 0 ≤ 4 * R ^ 2)
    hΔ_nn he₀ hrec (Nat.sub_le n 1) hn
  have hsum_ico : ∑ k ∈ Finset.Ico 1 n, ‖wGSeq k - wGStar k‖ ^ 2 =
      ∑ j ∈ Finset.range (n - 1), e j :=
    sum_Ico_one_eq_sum_range_pred (fun k ↦ ‖wGSeq k - wGStar k‖ ^ 2) hn
  have havg_re :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n, ‖wGSeq k - wGStar k‖ ^ 2 ≤
        (1 / (h * (n : ℝ))) * (8 * R ^ 2 / κ) +
          (1 / h ^ 2 * (mdp.tau⁻¹ + χ * lam)) * (4 * CdriftG / κ ^ 2) := by
    rw [hsum_ico]
    refine havg_sq.trans_eq ?_
    ring
  set Cgrad := actorGradBound σ mdp QMax
  have hsub : ∀ k ∈ Finset.Ico 1 n,
      0 ≤ actorObjective x hx_meas σ (ρSeq k) (wGSeq k) (πSeq k) -
          actorObjective x hx_meas σ (ρSeq k) (wGStar k) (πSeq k) ∧
        actorObjective x hx_meas σ (ρSeq k) (wGSeq k) (πSeq k) -
            actorObjective x hx_meas σ (ρSeq k) (wGStar k) (πSeq k) ≤
          (Cgrad + L * R) * ‖wGSeq k - wGStar k‖ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    set m := k - 1
    have hkm : k = m + 1 := by omega
    rw [hkm]
    let _ := hprob (m + 1)
    have hmem : wGSeq (m + 1) ∈ paramBall d R := hwGSeq_mem_succ m
    refine ⟨sub_nonneg.mpr ((hwGStar_mem_min (m + 1)).2 hmem), ?_⟩
    have hsmooth := hasLipschitzGrad_actorObjective_gibbsTarget mdp hx hσ R hχ₀ hχ₁ h ρ w₀
      hC2 hbdd hcurv (m + 1)
    have hgrad := norm_gradient_actorObjective_gibbsTarget_le mdp hx hσ (ρSeq (m + 1))
      hQMax QHat hQ (m + 1) (wGStar (m + 1))
    exact sub_le_gradBound_add_mul_norm_of_hasLipschitzGrad hsmooth hmem
      (hwGStar_mem_min (m + 1)).1 hgrad
  have hC3_nn : 0 ≤ Cgrad + L * R := add_nonneg (actorGradBound_nonneg hσ mdp hQMax)
    (mul_nonneg (actorSmoothConst_pos mdp hbdd).le hR)
  have hCi_nn : 0 ≤ 8 * R ^ 2 / κ := div_nonneg (by positivity) hκ_pos.le
  have hCt_nn : 0 ≤ 4 * CdriftG / κ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hCdriftG_nn) (sq_nonneg _)
  have hcard_le : (Finset.Ico 1 n).card ≤ n := by rw [Nat.card_Ico]; omega
  have hB_nn : 0 ≤ 1 / h ^ 2 * (mdp.tau⁻¹ + χ * lam) :=
    mul_nonneg (by positivity) (add_nonneg (inv_nonneg.mpr mdp.tau_pos.le) hχ₀)
  have hfinal := avg_sqrt_subopt_le_tracking hn hcard_le hC3_nn hCi_nn hCt_nn
    (by positivity : 0 ≤ 1 / (h * (n : ℝ))) hB_nn hsub (fun k _ ↦ norm_nonneg _) havg_re
  simpa only [gibbsTrackingConst_def] using hfinal

end Papers.arxiv_2609_35466
