module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10337.StarPotentials

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete-Time Unfair Star Mirror Descent

Self-contained discrete-time formalization of the unfair-star proximal Bregman mirror-descent
step (the core node-level engine of Bubeck–Cohen–Lee–Lee [SODA 2019]) with exact constants
$C = 256, \kappa = 16, B_0 = 2, \tau = 8$.

Each arbitrary nonnegative cost vector $c : \mathrm{Fin}\; d \to \mathbb{R}_{\ge 0}$ is handled by
splitting into $K$ small proximal steps (avoiding continuous-time ODEs) and tracking the stored
excess potential
$E(p_{\mathrm{obs}}, p_{\mathrm{int}}) = W \|p_{\mathrm{int}} - p_{\mathrm{obs}}\|_1$.

## Main definitions

* `Papers.arxiv_2602_10337.StarData.proxStep`: single proximal Bregman mirror-descent step on
  the probability simplex $\Delta_d$.
* `Papers.arxiv_2602_10337.StarData.starStep`: full single-request update
  `(p_obs, p_int) ↦ (p_obs', p_int')` via sub-step splitting.

## Main results

* `Papers.arxiv_2602_10337.StarData.starStep_spec`: for every $k \in \mathrm{Fin}\; d$,
  $$\sum_i p'_{\mathrm{obs}, i} c_i + W \|p'_{\mathrm{obs}} - p_{\mathrm{obs}}\|_1 +
    \Delta\left(\frac{100}{39}\Psi^{\mathrm{shift}}_{\mathrm{pot}}(p_{\mathrm{int}}) +
    E(p_{\mathrm{obs}}, p_{\mathrm{int}})\right) \le
    R \frac{c_k}{r_k} + D_\Phi(e_k \| p_{\mathrm{int}}) - D_\Phi(e_k \| p'_{\mathrm{int}}).$$
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2602_10337

namespace StarData

variable {d : ℕ} (S : StarData d)

/-! ### Proximal Bregman Step and Elementary KKT Optimality -/

/-- Proximal objective $F(q) = \sum_i \gamma_i c_i q_i + D_\Phi(q \| p)$. -/
noncomputable def proxObj (p c q : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, S.γ i * c i * q i) + S.bregman p q

private lemma continuousOn_sum_real {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_prox_minimizer {p : Fin d → ℝ} (hp : IsSimplex p) (c : Fin d → ℝ) :
    ∃ p' : Fin d → ℝ, IsSimplex p' ∧ ∀ q : Fin d → ℝ, IsSimplex q →
      S.proxObj p c p' ≤ S.proxObj p c q := by
  have hd := S.hd
  let Δ : Set (Fin d → ℝ) := { q | IsSimplex q }
  have hne : Δ.Nonempty := ⟨basisVec ⟨0, by omega⟩, basisVec_isSimplex _⟩
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    intro q hq i _
    exact ⟨hq.1 i, isSimplex_le_one hq i⟩
  have hclosed : IsClosed Δ := by
    have h1 : Δ = (⋂ i : Fin d, { q : Fin d → ℝ | 0 ≤ q i }) ∩
        { q : Fin d → ℝ | (∑ i : Fin d, q i) = 1 } := by
      ext q; simp [Δ, isSimplex_iff]
    rw [h1]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · have hcont_sum : Continuous (fun q : Fin d → ℝ ↦ ∑ i : Fin d, q i) := by
        rw [← continuousOn_univ]
        exact continuousOn_sum_real fun i _ ↦ (continuous_apply i).continuousOn
      exact isClosed_eq hcont_sum continuous_const
  have hcomp : IsCompact Δ := hbox.of_isClosed_subset hclosed hsub
  have hcont : ContinuousOn (S.proxObj p c) Δ := by
    have hobj : S.proxObj p c = fun q ↦ (∑ i : Fin d, S.γ i * c i * q i) +
        ∑ i : Fin d, S.W * S.a i *
          ((q i + S.δ i) * Real.log ((q i + S.δ i) / (p i + S.δ i)) - (q i - p i)) := by
      funext q; unfold proxObj; rw [S.bregman_eq_sum]
    rw [hobj]
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_sum_real fun i _ ↦
        (continuous_const.mul (continuous_apply i)).continuousOn
    · refine continuousOn_sum_real fun i _ ↦ ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.sub ?_ ((continuous_apply i).sub continuous_const).continuousOn
      refine ContinuousOn.mul ((continuous_apply i).add continuous_const).continuousOn ?_
      refine ContinuousOn.log ?_ fun q hq ↦ ?_
      · exact (((continuous_apply i).add continuous_const).div_const _).continuousOn
      · have hA : 0 < q i + S.δ i := add_pos_of_nonneg_of_pos (hq.1 i) (S.δ_pos i)
        have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
        exact (div_pos hA hB).ne'
  obtain ⟨p', hp', hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨p', hp', fun q hq ↦ hmin hq⟩

/-- Single proximal Bregman mirror-descent step on the unfair star. -/
noncomputable def proxStep {p : Fin d → ℝ} (hp : IsSimplex p) (c : Fin d → ℝ) : Fin d → ℝ :=
  (S.exists_prox_minimizer hp c).choose

theorem proxStep_isSimplex {p : Fin d → ℝ} (hp : IsSimplex p) (c : Fin d → ℝ) :
    IsSimplex (S.proxStep hp c) :=
  (S.exists_prox_minimizer hp c).choose_spec.1

private lemma proxStep_isMin {p : Fin d → ℝ} (hp : IsSimplex p) (c : Fin d → ℝ)
    {q : Fin d → ℝ} (hq : IsSimplex q) :
    S.proxObj p c (S.proxStep hp c) ≤ S.proxObj p c q :=
  (S.exists_prox_minimizer hp c).choose_spec.2 q hq

/-- Elementary derivative-free KKT characterization of `proxStep`. -/
private lemma proxStep_kkt {p : Fin d → ℝ} (hp : IsSimplex p) {c : Fin d → ℝ}
    (hc : ∀ i, 0 ≤ c i) :
    let p' := S.proxStep hp c
    ∃ (lam : ℝ) (μ : Fin d → ℝ),
      0 ≤ lam ∧
      (∀ i : Fin d, 0 ≤ μ i) ∧
      (∀ i : Fin d, μ i * p' i = 0) ∧
      (∃ k : Fin d, lam ≤ S.γ k * c k) ∧
      ∀ i : Fin d,
        S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) = lam - S.γ i * c i + μ i := by
  set p' := S.proxStep hp c
  have hp' : IsSimplex p' := S.proxStep_isSimplex hp c
  let g : Fin d → ℝ := fun i ↦
    S.γ i * c i + S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i))
  have horder : ∀ i j : Fin d, 0 < p' j → g j ≤ g i := by
    intro i j hp'j
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · by_contra hlt
      push Not at hlt
      have hAi : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
      have hAj : 0 < p' j + S.δ j := add_pos_of_nonneg_of_pos (hp'.1 j) (S.δ_pos j)
      have hBi : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
      have hBj : 0 < p j + S.δ j := add_pos_of_nonneg_of_pos (hp.1 j) (S.δ_pos j)
      let C₀ : ℝ := S.W * S.a i / (p' i + S.δ i) + S.W * S.a j / (p' j + S.δ j)
      have hC0_pos : 0 < C₀ := by
        dsimp only [C₀]
        exact add_pos (div_pos (mul_pos S.hW (S.a_pos i)) hAi)
          (div_pos (mul_pos S.hW (S.a_pos j)) hAj)
      let t : ℝ := min (p' j) ((g j - g i) / (2 * C₀))
      have ht_pos : 0 < t := lt_min hp'j (div_pos (sub_pos.mpr hlt) (by linarith))
      have ht_le_pj : t ≤ p' j := min_le_left _ _
      have ht_le_gap : t ≤ (g j - g i) / (2 * C₀) := min_le_right _ _
      have hAjt : 0 < p' j + S.δ j - t := by linarith [S.δ_pos j]
      let q : Fin d → ℝ := fun m ↦ if m = i then p' i + t else if m = j then p' j - t else p' m
      have hq : IsSimplex q := by
        rw [isSimplex_iff]
        refine ⟨fun m ↦ ?_, ?_⟩
        · dsimp only [q]
          split_ifs
          · linarith [hp'.1 i]
          · linarith
          · exact hp'.1 m
        · have hdiff : (∑ m : Fin d, (q m - p' m)) = 0 := by
            have h1 : ∀ m : Fin d, q m - p' m =
                (if m = i then t else 0) + (if m = j then -t else 0) := by
              intro m; dsimp only [q]
              by_cases hmi : m = i
              · subst hmi; simp [hij]
              · by_cases hmj : m = j
                · subst hmj; simp [Ne.symm hij]
                · simp [hmi, hmj]
            simp_rw [h1, Finset.sum_add_distrib]
            simp
          rw [Finset.sum_sub_distrib, hp'.2] at hdiff
          linarith
      have hmin := S.proxStep_isMin hp c hq
      have hdiff_obj : S.proxObj p c q - S.proxObj p c p' ≤
          t * (g i - g j) + t ^ 2 * C₀ := by
        have hterm_add : ∀ (A B : ℝ), 0 < A → 0 < B →
            (A + t) * Real.log ((A + t) / B) - A * Real.log (A / B) - t ≤
              t * Real.log (A / B) + t ^ 2 / A := by
          intro A B hA hB
          have hdiv_eq : (A + t) / B = (A / B) * ((A + t) / A) := by field_simp [hA.ne', hB.ne']
          rw [hdiv_eq, Real.log_mul (div_pos hA hB).ne' (div_pos (by linarith) hA).ne']
          have hlog1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < A + t) hA)
          have hmul := mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ A + t)
          have halg : (A + t) * ((A + t) / A - 1) - t = t ^ 2 / A := by
            field_simp [hA.ne']; ring
          linarith
        have hterm_sub : ∀ (A B : ℝ), 0 < A → 0 < B → 0 < A - t →
            (A - t) * Real.log ((A - t) / B) - A * Real.log (A / B) + t ≤
              -t * Real.log (A / B) + t ^ 2 / A := by
          intro A B hA hB hAt
          have hdiv_eq : (A - t) / B = (A / B) * ((A - t) / A) := by field_simp [hA.ne', hB.ne']
          rw [hdiv_eq, Real.log_mul (div_pos hA hB).ne' (div_pos hAt hA).ne']
          have hlog1 := Real.log_le_sub_one_of_pos (div_pos hAt hA)
          have hmul := mul_le_mul_of_nonneg_left hlog1 hAt.le
          have halg : (A - t) * ((A - t) / A - 1) + t = t ^ 2 / A := by
            field_simp [hA.ne']; ring
          linarith
        have hsum_diff : S.proxObj p c q - S.proxObj p c p' =
            ∑ m : Fin d,
              (S.γ m * c m * (q m - p' m) +
                S.W * S.a m * (((q m + S.δ m) * Real.log ((q m + S.δ m) / (p m + S.δ m)) -
                  (q m - p m)) -
                  ((p' m + S.δ m) * Real.log ((p' m + S.δ m) / (p m + S.δ m)) -
                    (p' m - p m)))) := by
          unfold proxObj
          rw [S.bregman_eq_sum p q, S.bregman_eq_sum p p']
          have : ((∑ m, S.γ m * c m * q m) + ∑ m, S.W * S.a m *
                ((q m + S.δ m) * Real.log ((q m + S.δ m) / (p m + S.δ m)) - (q m - p m))) -
              ((∑ m, S.γ m * c m * p' m) + ∑ m, S.W * S.a m *
                ((p' m + S.δ m) * Real.log ((p' m + S.δ m) / (p m + S.δ m)) - (p' m - p m))) =
              (∑ m, (S.γ m * c m * q m - S.γ m * c m * p' m)) +
                ∑ m, (S.W * S.a m *
                  ((q m + S.δ m) * Real.log ((q m + S.δ m) / (p m + S.δ m)) - (q m - p m)) -
                  S.W * S.a m *
                  ((p' m + S.δ m) * Real.log ((p' m + S.δ m) / (p m + S.δ m)) -
                    (p' m - p m))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum_diff]
        have hzero : ∀ m : Fin d, m ∉ ({i, j} : Finset (Fin d)) →
            S.γ m * c m * (q m - p' m) +
              S.W * S.a m * (((q m + S.δ m) * Real.log ((q m + S.δ m) / (p m + S.δ m)) -
                (q m - p m)) -
                ((p' m + S.δ m) * Real.log ((p' m + S.δ m) / (p m + S.δ m)) -
                  (p' m - p m))) = 0 := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have hqm : q m = p' m := by dsimp only [q]; simp [hm.1, hm.2]
          rw [hqm]; ring
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d)))
          (fun m _ hm ↦ hzero m hm), Finset.sum_pair hij]
        have hqi : q i = p' i + t := by dsimp only [q]; simp
        have hqj : q j = p' j - t := by dsimp only [q]; simp [Ne.symm hij]
        rw [hqi, hqj]
        have hti := hterm_add (p' i + S.δ i) (p i + S.δ i) hAi hBi
        have htj := hterm_sub (p' j + S.δ j) (p j + S.δ j) hAj hBj hAjt
        have hmi := mul_le_mul_of_nonneg_left hti (mul_pos S.hW (S.a_pos i)).le
        have hmj := mul_le_mul_of_nonneg_left htj (mul_pos S.hW (S.a_pos j)).le
        have h1i : p' i + t + S.δ i = (p' i + S.δ i) + t := by ring
        have h1j : p' j - t + S.δ j = (p' j + S.δ j) - t := by ring
        rw [h1i, h1j]
        dsimp only [g, C₀]
        have halg1 : S.W * S.a i * (t * Real.log ((p' i + S.δ i) / (p i + S.δ i)) +
            t ^ 2 / (p' i + S.δ i)) =
            t * (S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i))) +
              t ^ 2 * (S.W * S.a i / (p' i + S.δ i)) := by ring
        have halg2 : S.W * S.a j * (-t * Real.log ((p' j + S.δ j) / (p j + S.δ j)) +
            t ^ 2 / (p' j + S.δ j)) =
            -t * (S.W * S.a j * Real.log ((p' j + S.δ j) / (p j + S.δ j))) +
              t ^ 2 * (S.W * S.a j / (p' j + S.δ j)) := by ring
        linarith
      have hneg : t * (g i - g j) + t ^ 2 * C₀ < 0 := by
        have htc : t * C₀ ≤ (g j - g i) / 2 := by
          have := mul_le_mul_of_nonneg_right ht_le_gap hC0_pos.le
          have heq : (g j - g i) / (2 * C₀) * C₀ = (g j - g i) / 2 := by
            field_simp [hC0_pos.ne']
          linarith
        nlinarith
      linarith
  have hd_pos : 0 < d := by have := S.hd; omega
  have hne : (Finset.univ.image g).Nonempty :=
    ⟨g ⟨0, hd_pos⟩, Finset.mem_image_of_mem g (Finset.mem_univ _)⟩
  let lam := (Finset.univ.image g).min' hne
  let μ : Fin d → ℝ := fun i ↦ g i - lam
  have hlam_le : ∀ i : Fin d, lam ≤ g i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hμ_nn : ∀ i : Fin d, 0 ≤ μ i := fun i ↦ sub_nonneg.mpr (hlam_le i)
  have hcomp : ∀ i : Fin d, μ i * p' i = 0 := by
    intro i
    rcases eq_or_lt_of_le (hp'.1 i) with h0 | hpos
    · rw [← h0, mul_zero]
    · have hle : ∀ j : Fin d, g i ≤ g j := fun j ↦ horder j i hpos
      have hmin_ge : g i ≤ lam := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image g) hne)
        dsimp only [lam]; rw [← hj]; exact hle j
      have heq : g i = lam := le_antisymm hmin_ge (hlam_le i)
      dsimp only [μ]; rw [heq, sub_self, zero_mul]
  have hlam_nn : 0 ≤ lam := by
    have hex_ge : ∃ j : Fin d, 0 < p' j ∧ p j ≤ p' j := by
      by_contra hall
      push Not at hall
      have hlt_sum : ∑ j : Fin d, p' j < ∑ j : Fin d, p j := by
        have hle_each : ∀ j : Fin d, p' j ≤ p j := by
          intro j
          rcases eq_or_lt_of_le (hp'.1 j) with h0 | hpos
          · rw [← h0]; exact hp.1 j
          · exact (hall j hpos).le
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, 0 < p' j₀ := by
          by_contra h0
          push Not at h0
          have hsum0 : ∑ j : Fin d, p' j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ le_antisymm (h0 j) (hp'.1 j)
          linarith [hp'.2]
        exact Finset.sum_lt_sum (fun j _ ↦ hle_each j) ⟨j₀, Finset.mem_univ j₀, hall j₀ hj₀⟩
      linarith [hp.2, hp'.2]
    rcases hex_ge with ⟨j, hp'j, hge⟩
    have hμ0 : μ j = 0 := (mul_eq_zero.mp (hcomp j)).resolve_right hp'j.ne'
    have hgj : lam = g j := by dsimp only [μ] at hμ0; linarith
    have hlog_nn : 0 ≤ Real.log ((p' j + S.δ j) / (p j + S.δ j)) :=
      Real.log_nonneg ((one_le_div (add_pos_of_nonneg_of_pos (hp.1 j) (S.δ_pos j))).mpr
        (by linarith))
    have hgc : 0 ≤ S.γ j * c j := mul_nonneg (S.γ_pos j).le (hc j)
    have hWa : 0 ≤ S.W * S.a j := (mul_pos S.hW (S.a_pos j)).le
    rw [hgj]; dsimp only [g]; nlinarith
  have hex_ub : ∃ k : Fin d, lam ≤ S.γ k * c k := by
    have hex_le : ∃ k : Fin d, p' k ≤ p k := by
      by_contra hall
      push Not at hall
      have hlt_sum : ∑ k : Fin d, p k < ∑ k : Fin d, p' k :=
        Finset.sum_lt_sum (fun k _ ↦ (hall k).le) ⟨⟨0, hd_pos⟩, Finset.mem_univ _, hall _⟩
      linarith [hp.2, hp'.2]
    rcases hex_le with ⟨k, hle⟩
    refine ⟨k, ?_⟩
    have hlog_np : Real.log ((p' k + S.δ k) / (p k + S.δ k)) ≤ 0 :=
      Real.log_nonpos (div_pos (add_pos_of_nonneg_of_pos (hp'.1 k) (S.δ_pos k))
        (add_pos_of_nonneg_of_pos (hp.1 k) (S.δ_pos k))).le
        ((div_le_one (add_pos_of_nonneg_of_pos (hp.1 k) (S.δ_pos k))).mpr (by linarith))
    have hWa : 0 ≤ S.W * S.a k := (mul_pos S.hW (S.a_pos k)).le
    have hgk := hlam_le k
    dsimp only [g] at hgk
    nlinarith
  refine ⟨lam, μ, hlam_nn, hμ_nn, hcomp, hex_ub, fun i ↦ ?_⟩
  dsimp only [μ, g]; ring

/-! ### Small-Step Movement + Service Inequality -/

private lemma kl_upper_of_abs_log_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlog : |Real.log (A / B)| ≤ (1 : ℝ) / 100) :
    A * Real.log (A / B) - (A - B) ≤ (1 : ℝ) / 50 * |A - B| := by
  set u := Real.log (A / B)
  have hexp : Real.exp u = A / B := Real.exp_log (div_pos hA hB)
  have hu1 : -((1 : ℝ) / 100) ≤ u ∧ u ≤ (1 : ℝ) / 100 := abs_le.mp hlog
  have h1 : A / B - 1 ≤ (1 : ℝ) / 50 := by
    have hneg := Real.add_one_le_exp (-u)
    rw [Real.exp_neg, hexp] at hneg
    have hpos : (0 : ℝ) < 99 / 100 := by norm_num
    have hle : 99 / 100 ≤ (A / B)⁻¹ := by linarith
    have hinv : A / B ≤ 100 / 99 := by
      rw [← inv_inv (A / B)]
      exact (inv_anti₀ hpos hle).trans (by norm_num)
    linarith
  have h2 : -((1 : ℝ) / 50) ≤ A / B - 1 := by
    have hpos := Real.add_one_le_exp u
    rw [hexp] at hpos
    linarith
  have habs_ratio : |A / B - 1| ≤ (1 : ℝ) / 50 := abs_le.mpr ⟨h2, h1⟩
  have hkl1 : A * Real.log (A / B) - (A - B) ≤ (A - B) * (A / B - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hA hB)
    have hmul := mul_le_mul_of_nonneg_left h hA.le
    have halg : A * (A / B - 1) - (A - B) = (A - B) * (A / B - 1) := by
      field_simp [hB.ne']
    linarith
  have hprod : (A - B) * (A / B - 1) ≤ |A - B| * |A / B - 1| := by
    rw [← abs_mul]; exact le_abs_self _
  have hfinal : |A - B| * |A / B - 1| ≤ (1 : ℝ) / 50 * |A - B| := by
    have := mul_le_mul_of_nonneg_left habs_ratio (abs_nonneg (A - B))
    linarith
  linarith

/-- One-step service + movement + potential inequality for a small cost vector satisfying
$\gamma_j c_j \le W a_i / 100$ for all $i, j$. -/
private theorem proxStep_small_bound {p : Fin d → ℝ} (hp : IsSimplex p) {c : Fin d → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hsmall : ∀ i j : Fin d, S.γ j * c j ≤ S.W * S.a i / 100)
    (k : Fin d) :
    let p' := S.proxStep hp c
    (∑ i : Fin d, p' i * c i) + S.W * l1Dist p p' +
        (100 : ℝ) / 39 * (S.psiPot p' - S.psiPot p) ≤
      S.R * (c k / S.r k) + S.bregman p (basisVec k) - S.bregman p' (basisVec k) := by
  set p' := S.proxStep hp c
  have hp' : IsSimplex p' := S.proxStep_isSimplex hp c
  obtain ⟨lam, μ, hlam_nn, hμ_nn, hcomp, ⟨j_ub, hlam_ub⟩, hkkt⟩ := S.proxStep_kkt hp hc
  change ∀ i : Fin d, μ i * p' i = 0 at hcomp
  change ∀ i : Fin d, S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
    lam - S.γ i * c i + μ i at hkkt
  -- Part 1: (EQ1) 3-point Bregman inequality
  have heq1 : (∑ i : Fin d, p' i * c i) +
      (∑ i : Fin d, (S.R - S.r i) / S.r i * (p' i * c i)) ≤
      S.R * (c k / S.r k) + S.bregman p (basisVec k) - S.bregman p' (basisVec k) := by
    have h3 := S.bregman_three_point hp hp' (basisVec_isSimplex k)
    have hbp : 0 ≤ S.bregman p p' := S.bregman_nonneg hp hp'
    have hsum : ∑ i : Fin d, S.W * S.a i * (basisVec k i - p' i) *
        Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
        (∑ i : Fin d, S.γ i * c i * p' i) - S.γ k * c k + μ k := by
      have hterm : ∀ i : Fin d,
          S.W * S.a i * (basisVec k i - p' i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
          lam * (basisVec k i - p' i) + S.γ i * c i * p' i -
            S.γ i * c i * basisVec k i + μ i * basisVec k i := by
        intro i
        have hki := hkkt i
        have hci := hcomp i
        calc S.W * S.a i * (basisVec k i - p' i) * Real.log ((p' i + S.δ i) / (p i + S.δ i))
            = (basisVec k i - p' i) * (S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i))) :=
              by ring
          _ = (basisVec k i - p' i) * (lam - S.γ i * c i + μ i) := by rw [hki]
          _ = lam * (basisVec k i - p' i) + S.γ i * c i * p' i -
                S.γ i * c i * basisVec k i + μ i * basisVec k i - μ i * p' i := by ring
          _ = lam * (basisVec k i - p' i) + S.γ i * c i * p' i -
                S.γ i * c i * basisVec k i + μ i * basisVec k i := by rw [hci, sub_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, (basisVec_isSimplex k).2, hp'.2, sub_self, mul_zero, zero_add]
      have h1 : (∑ i : Fin d, S.γ i * c i * basisVec k i) = S.γ k * c k := by
        simp only [basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have h2 : (∑ i : Fin d, μ i * basisVec k i) = μ k := by
        simp only [basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [h1, h2]
    have hγ_split : ∀ i : Fin d,
        S.γ i * c i * p' i = p' i * c i + (S.R - S.r i) / S.r i * (p' i * c i) := by
      intro i; rw [S.γ_eq i]; field_simp [(S.r_pos i).ne']; ring
    have hsum_split : (∑ i : Fin d, S.γ i * c i * p' i) =
        (∑ i : Fin d, p' i * c i) + ∑ i : Fin d, (S.R - S.r i) / S.r i * (p' i * c i) := by
      simp_rw [hγ_split, Finset.sum_add_distrib]
    have hγk : S.γ k * c k = S.R * (c k / S.r k) := by rw [S.γ_eq k]; ring
    have hμk := hμ_nn k
    linarith
  -- Part 2: Step-size log bound |log((p'_i + δ_i)/(p_i + δ_i))| ≤ 1/100
  have habs_log : ∀ i : Fin d, |Real.log ((p' i + S.δ i) / (p i + S.δ i))| ≤ (1 : ℝ) / 100 := by
    intro i
    have hWa : 0 < S.W * S.a i := mul_pos S.hW (S.a_pos i)
    have hki := hkkt i
    rw [abs_le]
    constructor
    · have h1 : -(S.W * S.a i / 100) ≤
          S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) := by
        have hs := hsmall i i
        have hμi := hμ_nn i
        linarith
      nlinarith
    · by_cases hgt : p i < p' i
      · have hp'pos : 0 < p' i := lt_of_le_of_lt (hp.1 i) hgt
        have hμ0 : μ i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_right hp'pos.ne'
        have h1 : S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) ≤ S.W * S.a i / 100 := by
          have hs := hsmall i j_ub
          have hgc : 0 ≤ S.γ i * c i := mul_nonneg (S.γ_pos i).le (hc i)
          linarith
        nlinarith
      · push Not at hgt
        have hnp : Real.log ((p' i + S.δ i) / (p i + S.δ i)) ≤ 0 :=
          Real.log_nonpos (div_pos (add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i))
            (add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i))).le
            ((div_le_one (add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i))).mpr (by linarith))
        linarith
  let M : ℝ := S.W * ∑ i : Fin d, max (p' i - p i) 0
  let S' : ℝ := ∑ i : Fin d, p' i / S.a i * (S.γ i * c i)
  let dPsi : Fin d → ℝ := fun i ↦
    S.W * S.δ i * (Real.log (p' i + S.δ i) - Real.log (p i + S.δ i))
  have hM_nn : 0 ≤ M := mul_nonneg S.hW.le (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hS'_nn : 0 ≤ S' := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (hp'.1 i) (S.a_pos i).le) (mul_nonneg (S.γ_pos i).le (hc i))
  have hM_eq_neg : M = S.W * ∑ i : Fin d, max (p i - p' i) 0 := by
    dsimp only [M]
    congr 1
    have hdiff0 : ∑ i : Fin d, (p' i - p i) = 0 := by
      rw [Finset.sum_sub_distrib, hp'.2, hp.2, sub_self]
    have hsplit : ∀ i : Fin d, p' i - p i = max (p' i - p i) 0 - max (p i - p' i) 0 := by
      intro i
      by_cases h : p i ≤ p' i
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hsum_eq : (∑ i : Fin d, (p' i - p i)) =
        (∑ i : Fin d, max (p' i - p i) 0) - ∑ i : Fin d, max (p i - p' i) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsplit i
    linarith
  have hl1_eq : S.W * l1Dist p p' = 2 * M := by
    have habs : ∀ i : Fin d, |p' i - p i| = max (p' i - p i) 0 + max (p i - p' i) 0 := by
      intro i
      by_cases h : p i ≤ p' i
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [abs_of_neg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    rw [l1Dist_eq_sum]
    have hsum : (∑ i : Fin d, |p' i - p i|) =
        (∑ i : Fin d, max (p' i - p i) 0) + ∑ i : Fin d, max (p i - p' i) 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ habs i
    rw [hsum, mul_add, ← hM_eq_neg]
    dsimp only [M]; ring
  have hdPsi_eq : ∀ i : Fin d,
      dPsi i = S.W * S.δ i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) := fun i ↦ by
    have hA : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
    have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
    dsimp only [dPsi]; rw [Real.log_div hA.ne' hB.ne']
  have hdPsi_all : S.psiAll p' - S.psiAll p = ∑ i : Fin d, dPsi i := by
    rw [S.psiAll_eq_sum, S.psiAll_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [dPsi]; ring
  have hdPsi_light : S.psiLight p' - S.psiLight p =
      ∑ i : Fin d, if S.N < 2 * S.n i then 0 else dPsi i := by
    rw [S.psiLight_eq_sum, S.psiLight_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [dPsi]; split_ifs <;> ring
  have hexact : ∀ i : Fin d,
      S.W * (p' i + S.δ i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
      p' i / S.a i * (lam - S.γ i * c i) + dPsi i := by
    intro i
    have ha := S.a_pos i
    have hki := hkkt i
    have hci := hcomp i
    rw [hdPsi_eq i]
    have h1 : S.W * p' i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
        p' i / S.a i * (S.W * S.a i * Real.log ((p' i + S.δ i) / (p i + S.δ i))) := by
      field_simp [ha.ne']
    have h2 : p' i / S.a i * (lam - S.γ i * c i + μ i) = p' i / S.a i * (lam - S.γ i * c i) := by
      have : p' i / S.a i * μ i = (μ i * p' i) / S.a i := by ring
      rw [mul_add, this, hci, zero_div, add_zero]
    rw [hki, h2] at h1
    linarith [show S.W * (p' i + S.δ i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
      S.W * p' i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) +
        S.W * S.δ i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) by ring]
  have hdPsi_le : ∀ i : Fin d, dPsi i ≤ S.δ i / S.a i * lam := by
    intro i
    rw [hdPsi_eq i]
    rcases eq_or_lt_of_le (hp'.1 i) with h0 | hpos
    · have hnp : Real.log ((p' i + S.δ i) / (p i + S.δ i)) ≤ 0 :=
        Real.log_nonpos (div_pos (add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i))
          (add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i))).le
          ((div_le_one (add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i))).mpr (by linarith [hp.1 i]))
      have h1 : S.W * S.δ i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos S.hW (S.δ_pos i)).le hnp
      have h2 : 0 ≤ S.δ i / S.a i * lam := mul_nonneg (div_pos (S.δ_pos i) (S.a_pos i)).le hlam_nn
      linarith
    · have hμ0 : μ i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_right hpos.ne'
      have hki := hkkt i
      rw [hμ0, add_zero] at hki
      have ha := S.a_pos i
      have h1 : S.W * S.δ i * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
          S.δ i / S.a i * (lam - S.γ i * c i) := by
        rw [← hki]; field_simp [ha.ne']
      have hgc : 0 ≤ S.γ i * c i := mul_nonneg (S.γ_pos i).le (hc i)
      have hda : 0 ≤ S.δ i / S.a i := (div_pos (S.δ_pos i) ha).le
      rw [h1]; nlinarith
  -- Part 3: Discrete (EQ2)
  have heq2 : lam * (∑ i : Fin d, p' i / S.a i) ≤
      S' - (S.psiAll p' - S.psiAll p) + (1 : ℝ) / 25 * M := by
    have hkl_sum :
        ∑ i : Fin d, S.W * (p' i + S.δ i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) ≤
          (1 : ℝ) / 25 * M := by
      have hzero : ∑ i : Fin d, S.W * (p' i - p i) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp'.2, hp.2, sub_self, mul_zero]
      have hle : ∑ i : Fin d,
          (S.W * (p' i + S.δ i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) -
            S.W * (p' i - p i)) ≤ (1 : ℝ) / 50 * (S.W * l1Dist p p') := by
        rw [l1Dist_eq_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hA : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
        have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
        have hkl := kl_upper_of_abs_log_le hA hB (habs_log i)
        have hsub : (p' i + S.δ i) - (p i + S.δ i) = p' i - p i := by ring
        rw [hsub] at hkl
        have hmul := mul_le_mul_of_nonneg_left hkl S.hW.le
        linarith
      rw [Finset.sum_sub_distrib, hzero, sub_zero, hl1_eq] at hle
      linarith
    have hsum_exact :
        ∑ i : Fin d, S.W * (p' i + S.δ i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) =
          lam * (∑ i : Fin d, p' i / S.a i) - S' + (S.psiAll p' - S.psiAll p) := by
      simp_rw [hexact, Finset.sum_add_distrib, ← hdPsi_all]
      have h1 : ∑ i : Fin d, p' i / S.a i * (lam - S.γ i * c i) =
          lam * (∑ i : Fin d, p' i / S.a i) - S' := by
        dsimp only [S']
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
    linarith
  -- Part 4: Unified Case A / Case B movement bound: (39/50) M + ΔΨ_pot ≤ 6 S'
  have hmove : (39 : ℝ) / 50 * M + (S.psiPot p' - S.psiPot p) ≤ 6 * S' := by
    by_cases hcaseB : ∃ iStar : Fin d, S.N < 2 * S.n iStar ∧ p iStar < p' iStar
    · rcases hcaseB with ⟨iStar, hstar, hinc⟩
      have hcoord_neg : ∀ i : Fin d,
          (49 : ℝ) / 50 * (S.W * max (p i - p' i) 0) +
            (if S.N < 2 * S.n i then 0 else dPsi i) ≤
          (p' i / S.a i * (S.γ i * c i)) +
            (if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) := by
        intro i
        have hsi_nn : 0 ≤ p' i / S.a i * (S.γ i * c i) :=
          mul_nonneg (div_nonneg (hp'.1 i) (S.a_pos i).le) (mul_nonneg (S.γ_pos i).le (hc i))
        by_cases hlt : p' i < p i
        · have hne : i ≠ iStar := fun h ↦ by subst h; linarith
          have hlight : ¬S.N < 2 * S.n i := fun h ↦ hne (S.heavy_unique h hstar)
          simp only [hlight, ↓reduceIte, max_eq_left (by linarith : 0 ≤ p i - p' i)]
          have hA : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
          have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
          have hkl := kl_upper_of_abs_log_le hA hB (habs_log i)
          have hsub : (p' i + S.δ i) - (p i + S.δ i) = p' i - p i := by ring
          rw [hsub, abs_of_neg (by linarith : p' i - p i < 0)] at hkl
          have hmul := mul_le_mul_of_nonneg_left hkl S.hW.le
          have hex := hexact i
          have hp_lam : 0 ≤ p' i / S.a i * lam :=
            mul_nonneg (div_nonneg (hp'.1 i) (S.a_pos i).le) hlam_nn
          have hδ_lam : 0 ≤ S.δ i / S.a i * lam :=
            mul_nonneg (div_pos (S.δ_pos i) (S.a_pos i)).le hlam_nn
          nlinarith
        · push Not at hlt
          rw [max_eq_right (by linarith : p i - p' i ≤ 0), mul_zero, mul_zero, zero_add]
          by_cases hhi : S.N < 2 * S.n i
          · simp only [hhi, ↓reduceIte, add_zero]; exact hsi_nn
          · simp only [hhi, ↓reduceIte]; linarith [hdPsi_le i]
      have hsumB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_neg i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hM_eq_neg,
        ← hdPsi_light, Finset.sum_add_distrib] at hsumB
      have hlight_sum : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) ≤
          lam * ∑ i : Fin d, p' i / S.a i := by
        have h1 : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) =
            lam * (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (S.sum_light_δ_div_a_le_of_heavy hstar hp') hlam_nn
      have hpa_nn : 0 ≤ lam * ∑ i : Fin d, p' i / S.a i :=
        mul_nonneg hlam_nn (Finset.sum_nonneg fun i _ ↦ div_nonneg (hp'.1 i) (S.a_pos i).le)
      rw [S.psiPot_eq, S.psiPot_eq]
      linarith
    · push Not at hcaseB
      have hcoord_pos : ∀ i : Fin d,
          S.W * max (p' i - p i) 0 ≤
            p' i / S.a i * lam + (if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) := by
        intro i
        have hpa_nn : 0 ≤ p' i / S.a i * lam :=
          mul_nonneg (div_nonneg (hp'.1 i) (S.a_pos i).le) hlam_nn
        have hδ_nn : 0 ≤ (if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (div_pos (S.δ_pos i) (S.a_pos i)).le hlam_nn
        by_cases hgt : p i < p' i
        · have hlight : ¬S.N < 2 * S.n i := fun hh ↦ not_le_of_gt hgt (hcaseB i hh)
          simp only [hlight, ↓reduceIte, max_eq_left (by linarith : 0 ≤ p' i - p i)]
          have hA : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
          have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
          have hkl := kl_term_nonneg hA hB
          have hsub : (p' i + S.δ i) - (p i + S.δ i) = p' i - p i := by ring
          rw [hsub] at hkl
          have hmul := mul_le_mul_of_nonneg_left hkl S.hW.le
          have hex := hexact i
          have hsi_nn : 0 ≤ p' i / S.a i * (S.γ i * c i) :=
            mul_nonneg (div_nonneg (hp'.1 i) (S.a_pos i).le) (mul_nonneg (S.γ_pos i).le (hc i))
          have hdp := hdPsi_le i
          nlinarith
        · push Not at hgt
          rw [max_eq_right (by linarith : p' i - p i ≤ 0), mul_zero]
          linarith
      have hM_le : M ≤ 3 * (lam * ∑ i : Fin d, p' i / S.a i) := by
        have hsumA := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_pos i
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsumA
        have h1 : (∑ i : Fin d, p' i / S.a i * lam) = lam * ∑ i : Fin d, p' i / S.a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have h2 : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) =
            lam * (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have h3 := mul_le_mul_of_nonneg_left (S.sum_light_δ_div_a_le hp') hlam_nn
        dsimp only [M]
        linarith
      have hlight_le : S.psiLight p' - S.psiLight p ≤ 2 * (lam * ∑ i : Fin d, p' i / S.a i) := by
        rw [hdPsi_light]
        have h1 : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else dPsi i) ≤
            ∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hhi : S.N < 2 * S.n i
          · simp only [hhi, ↓reduceIte, le_rfl]
          · simp only [hhi, ↓reduceIte]; exact hdPsi_le i
        have h2 : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i * lam) =
            lam * (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have h3 := mul_le_mul_of_nonneg_left (S.sum_light_δ_div_a_le hp') hlam_nn
        linarith
      rw [S.psiPot_eq, S.psiPot_eq]
      linarith
  -- Part 5: Combine (EQ1) and movement bound
  have hS'_eq : S' = (1 : ℝ) / 16 * ∑ i : Fin d, (S.R - S.r i) / S.r i * (p' i * c i) := by
    dsimp only [S']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hga := S.γ_div_a i
    have : p' i / S.a i * (S.γ i * c i) = (S.γ i / S.a i) * (p' i * c i) := by ring
    rw [this, hga]; ring
  dsimp only
  rw [hl1_eq]
  have hcomb : 2 * M + (100 : ℝ) / 39 * (S.psiPot p' - S.psiPot p) ≤
      (25 : ℝ) / 26 * ∑ i : Fin d, (S.R - S.r i) / S.r i * (p' i * c i) := by
    have hmul := mul_le_mul_of_nonneg_left hmove (by norm_num : (0 : ℝ) ≤ 100 / 39)
    rw [hS'_eq] at hmul
    linarith
  have hsurp_nn : 0 ≤ ∑ i : Fin d, (S.R - S.r i) / S.r i * (p' i * c i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_pos (S.R_sub_r_pos i) (S.r_pos i)).le (mul_nonneg (hp'.1 i) (hc i))
  linarith

/-! ### Sub-Step Splitting Reduction for Arbitrary Nonnegative Costs -/

private def listServ (c : Fin d → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | q :: rest => (∑ i : Fin d, q i * c i) + listServ c rest

private def listL1 (p : Fin d → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | q :: rest => l1Dist p q + listL1 q rest

private noncomputable def listBest (c : Fin d → ℝ) (fallback : Fin d → ℝ) :
    List (Fin d → ℝ) → (Fin d → ℝ)
  | [] => fallback
  | [q] => q
  | q :: r :: rest =>
    let b := listBest c fallback (r :: rest)
    if (∑ i : Fin d, q i * c i) ≤ (∑ i : Fin d, b i * c i) then q else b

private lemma listBest_mem (c : Fin d → ℝ) (fallback : Fin d → ℝ) :
    ∀ qs : List (Fin d → ℝ), qs ≠ [] → listBest c fallback qs ∈ qs
  | [], h => absurd rfl h
  | [q], _ => List.mem_cons_self
  | q :: r :: rest, _ => by
    unfold listBest
    dsimp only
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (listBest_mem c fallback (r :: rest) (List.cons_ne_nil r rest))

private lemma listBest_le (c : Fin d → ℝ) (fallback : Fin d → ℝ) :
    ∀ qs : List (Fin d → ℝ), qs ≠ [] →
      (qs.length : ℝ) * (∑ i : Fin d, listBest c fallback qs i * c i) ≤ listServ c qs
  | [], h => absurd rfl h
  | [q], _ => by simp [listBest, listServ]
  | q :: r :: rest, _ => by
    have ih := listBest_le c fallback (r :: rest) (List.cons_ne_nil r rest)
    unfold listBest listServ
    dsimp only
    split_ifs with hle
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      have hlen_nn : (0 : ℝ) ≤ ((r :: rest).length : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hle
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith

/-- Run `K` iterated small proximal steps of cost `cSmall`, returning the list of iterates
and the final simplex point. -/
noncomputable def proxIterate (S : StarData d) (cSmall : Fin d → ℝ) :
    (K : ℕ) → (p : Fin d → ℝ) → IsSimplex p → List (Fin d → ℝ) × { q : Fin d → ℝ // IsSimplex q }
  | 0, p, hp => ([], ⟨p, hp⟩)
  | K + 1, _, hp =>
    let p₁ := S.proxStep hp cSmall
    let hp₁ := S.proxStep_isSimplex hp cSmall
    let res := S.proxIterate cSmall K p₁ hp₁
    (p₁ :: res.1, res.2)

private lemma proxIterate_length (S : StarData d) (cSmall : Fin d → ℝ) :
    ∀ (K : ℕ) (p : Fin d → ℝ) (hp : IsSimplex p),
      (S.proxIterate cSmall K p hp).1.length = K
  | 0, _, _ => rfl
  | K + 1, p, hp => by
    simp only [proxIterate, List.length_cons,
      proxIterate_length S cSmall K (S.proxStep hp cSmall) (S.proxStep_isSimplex hp cSmall)]

private lemma proxIterate_mem_isSimplex (S : StarData d) (cSmall : Fin d → ℝ) :
    ∀ (K : ℕ) (p : Fin d → ℝ) (hp : IsSimplex p) (q : Fin d → ℝ),
      q ∈ (S.proxIterate cSmall K p hp).1 → IsSimplex q
  | 0, _, _, _, hq => by cases hq
  | K + 1, p, hp, q, hq => by
    simp only [proxIterate, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact S.proxStep_isSimplex hp cSmall
    · exact proxIterate_mem_isSimplex S cSmall K _ _ q hq

private lemma proxIterate_spec {cSmall : Fin d → ℝ} (hc : ∀ i, 0 ≤ cSmall i)
    (hsmall : ∀ i j : Fin d, S.γ j * cSmall j ≤ S.W * S.a i / 100) :
    ∀ (K : ℕ) (p : Fin d → ℝ) (hp : IsSimplex p),
      let res := S.proxIterate cSmall K p hp
      let qs := res.1
      let pEnd := res.2.1
      l1Dist p pEnd ≤ listL1 p qs ∧
      (∀ q ∈ qs, l1Dist p q + l1Dist q pEnd ≤ listL1 p qs) ∧
      ∀ k : Fin d,
        listServ cSmall qs + S.W * listL1 p qs +
            (100 : ℝ) / 39 * (S.psiPot pEnd - S.psiPot p) ≤
          (K : ℝ) * (S.R * (cSmall k / S.r k)) +
            S.bregman p (basisVec k) - S.bregman pEnd (basisVec k) := by
  intro K
  induction K with
  | zero =>
    intro p hp
    simp only [proxIterate, List.not_mem_nil, false_implies, implies_true,
      listL1, l1Dist_self, listServ, mul_zero, add_zero, zero_add, sub_self, Nat.cast_zero,
      zero_mul, le_rfl, true_and]
  | succ m ih =>
    intro p hp
    set p₁ := S.proxStep hp cSmall
    set hp₁ := S.proxStep_isSimplex hp cSmall
    obtain ⟨htri_end, htri_mem, hbound⟩ := ih p₁ hp₁
    set res := S.proxIterate cSmall m p₁ hp₁
    refine ⟨?_, ?_, ?_⟩
    · simp only [proxIterate, listL1]
      exact (l1Dist_triangle p p₁ res.2.1).trans (add_le_add le_rfl htri_end)
    · intro q hq
      simp only [proxIterate, List.mem_cons] at hq
      simp only [proxIterate, listL1]
      rcases hq with rfl | hq
      · exact add_le_add le_rfl htri_end
      · have h1 := l1Dist_triangle p p₁ q
        have h2 := htri_mem q hq
        linarith
    · intro k
      simp only [proxIterate, listServ, listL1, Nat.cast_add, Nat.cast_one]
      have hstep := S.proxStep_small_bound hp hc hsmall k
      have hrest := hbound k
      linarith

/-- Positive sub-step count $K \ge 1$ guaranteeing $\gamma_j (c_j / K) \le W a_i / 100$ for all
$i, j \in \mathrm{Fin}\; d$. -/
noncomputable def stepSplitCount (c : Fin d → ℝ) : ℕ :=
  have hd_pos : 0 < d := by have := S.hd; omega
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let maxGC := (Finset.univ.image (fun j : Fin d ↦ S.γ j * c j)).max' (hne.image _)
  let minWa := (Finset.univ.image (fun i : Fin d ↦ S.W * S.a i)).min' (hne.image _)
  Nat.ceil (100 * maxGC / minWa) + 1

private lemma stepSplitCount_pos (c : Fin d → ℝ) : 0 < S.stepSplitCount c := by
  unfold stepSplitCount; exact Nat.succ_pos _

private lemma stepSplitCount_small (c : Fin d → ℝ) :
    ∀ i j : Fin d,
      S.γ j * (c j / (S.stepSplitCount c : ℝ)) ≤ S.W * S.a i / 100 := by
  intro i j
  have hd_pos : 0 < d := by have := S.hd; omega
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let fGC : Fin d → ℝ := fun m ↦ S.γ m * c m
  let fWa : Fin d → ℝ := fun m ↦ S.W * S.a m
  let maxGC := (Finset.univ.image fGC).max' (hne.image _)
  let minWa := (Finset.univ.image fWa).min' (hne.image _)
  have hmax : S.γ j * c j ≤ maxGC :=
    Finset.le_max' (Finset.univ.image fGC) (fGC j) (Finset.mem_image_of_mem fGC (Finset.mem_univ j))
  have hmin : minWa ≤ S.W * S.a i :=
    Finset.min'_le (Finset.univ.image fWa) (fWa i) (Finset.mem_image_of_mem fWa (Finset.mem_univ i))
  have hmin_pos : 0 < minWa := by
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fWa) (hne.image _))
    dsimp only [minWa]; rw [← hm]; exact mul_pos S.hW (S.a_pos m)
  have hK_pos : (0 : ℝ) < (S.stepSplitCount c : ℝ) := Nat.cast_pos.mpr (S.stepSplitCount_pos c)
  have hK_ge : 100 * maxGC / minWa ≤ (S.stepSplitCount c : ℝ) := by
    unfold stepSplitCount
    dsimp only
    have hc : 100 * maxGC / minWa ≤ (Nat.ceil (100 * maxGC / minWa) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hmul := (div_le_iff₀ hmin_pos).mp hK_ge
  have hstep1 : S.γ j * (c j / (S.stepSplitCount c : ℝ)) =
      (S.γ j * c j) / (S.stepSplitCount c : ℝ) := by ring
  rw [hstep1, div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 100)]
  nlinarith

/-- Full discrete-time unfair-star update `(p_obs, p_int) ↦ (p_obs', p_int')` on any nonnegative
cost vector `c : Fin d → ℝ`: executes `K = stepSplitCount c` small proximal steps from `p_int`
and outputs the best intermediate iterate `p_obs'` along with the final internal state `p_int'`. -/
noncomputable def starStep (p_int : Fin d → ℝ) (hp_int : IsSimplex p_int) (c : Fin d → ℝ) :
    { q : Fin d → ℝ // IsSimplex q } × { q : Fin d → ℝ // IsSimplex q } :=
  let K := S.stepSplitCount c
  let cSmall : Fin d → ℝ := fun i ↦ c i / (K : ℝ)
  let res := S.proxIterate cSmall K p_int hp_int
  have hne : res.1 ≠ [] := by
    intro hnil
    have hlen := S.proxIterate_length cSmall K p_int hp_int
    have hpos := S.stepSplitCount_pos c
    rw [hnil, List.length_nil] at hlen
    omega
  have hbest_simp : IsSimplex (listBest c p_int res.1) :=
    S.proxIterate_mem_isSimplex cSmall K p_int hp_int _ (listBest_mem c p_int res.1 hne)
  (⟨listBest c p_int res.1, hbest_simp⟩, res.2)

/-- **Master Unfair-Star Step Theorem**: for any pair of simplex states `(p_obs, p_int)` and any
nonnegative cost vector `c : Fin d → ℝ`, letting `(p_obs', p_int') := S.starStep p_int hp_int c`,
we have for every child `k : Fin d`:
$$\sum_i p'_{\mathrm{obs}, i} c_i + W \|p'_{\mathrm{obs}} - p_{\mathrm{obs}}\|_1 +
  \frac{100}{39}(\Psi^{\mathrm{shift}}_{\mathrm{pot}}(p'_{\mathrm{int}}) -
    \Psi^{\mathrm{shift}}_{\mathrm{pot}}(p_{\mathrm{int}})) +
  E(p'_{\mathrm{obs}}, p'_{\mathrm{int}}) - E(p_{\mathrm{obs}}, p_{\mathrm{int}}) \le
  R \frac{c_k}{r_k} + D_\Phi(e_k \| p_{\mathrm{int}}) - D_\Phi(e_k \| p'_{\mathrm{int}}).$$ -/
theorem starStep_spec {p_obs p_int : Fin d → ℝ} (hp_int : IsSimplex p_int)
    {c : Fin d → ℝ} (hc : ∀ i : Fin d, 0 ≤ c i) (k : Fin d) :
    let out := S.starStep p_int hp_int c
    let p_obs' := out.1.1
    let p_int' := out.2.1
    (∑ i : Fin d, p_obs' i * c i) + S.W * l1Dist p_obs p_obs' +
        (100 : ℝ) / 39 * (S.psiPotShift p_int' - S.psiPotShift p_int) +
        S.excessPot p_obs' p_int' - S.excessPot p_obs p_int ≤
      S.R * (c k / S.r k) + S.bregman p_int (basisVec k) - S.bregman p_int' (basisVec k) := by
  dsimp only [starStep]
  set K := S.stepSplitCount c
  set cSmall : Fin d → ℝ := fun i ↦ c i / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (S.stepSplitCount_pos c)
  have hcSmall : ∀ i : Fin d, 0 ≤ cSmall i := fun i ↦ div_nonneg (hc i) hK_pos.le
  have hsmall := S.stepSplitCount_small c
  have hlen := S.proxIterate_length cSmall K p_int hp_int
  obtain ⟨_, htri_mem, hbound⟩ := S.proxIterate_spec hcSmall hsmall K p_int hp_int
  set res := S.proxIterate cSmall K p_int hp_int
  have hne : res.1 ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hlen; have := S.stepSplitCount_pos c; omega
  set p_obs' := listBest c p_int res.1
  set p_int' := res.2.1
  have hmem : p_obs' ∈ res.1 := listBest_mem c p_int res.1 hne
  have hserv_scale : listServ cSmall res.1 = listServ c res.1 / (K : ℝ) := by
    have haux : ∀ l : List (Fin d → ℝ), listServ cSmall l = listServ c l / (K : ℝ) := by
      intro l
      induction l with
      | nil => simp [listServ]
      | cons q rest ih =>
        simp only [listServ, ih, add_div]
        congr 1
        dsimp only [cSmall]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact haux res.1
  have hserv_le : (∑ i : Fin d, p_obs' i * c i) ≤ listServ cSmall res.1 := by
    have hbest := listBest_le c p_int res.1 hne
    rw [hlen] at hbest
    rw [hserv_scale, le_div_iff₀ hK_pos]
    linarith
  have hmove_le : S.W * l1Dist p_obs p_obs' + S.excessPot p_obs' p_int' -
      S.excessPot p_obs p_int ≤ S.W * listL1 p_int res.1 := by
    rw [S.excessPot_eq, S.excessPot_eq]
    have h1 : l1Dist p_obs p_obs' ≤ l1Dist p_obs p_int + l1Dist p_int p_obs' :=
      l1Dist_triangle p_obs p_int p_obs'
    have h2 : l1Dist p_int p_obs' + l1Dist p_obs' p_int' ≤ listL1 p_int res.1 :=
      htri_mem p_obs' hmem
    have hW := S.hW
    nlinarith
  have hrhs_eq : (K : ℝ) * (S.R * (cSmall k / S.r k)) = S.R * (c k / S.r k) := by
    dsimp only [cSmall]
    field_simp [hK_pos.ne', (S.r_pos k).ne']
  have hbk := hbound k
  rw [hrhs_eq, ← S.psiPotShift_sub p_int p_int'] at hbk
  linarith

end StarData

end Papers.arxiv_2602_10337

end
