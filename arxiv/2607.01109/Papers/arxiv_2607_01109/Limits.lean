module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Aliabadi, Elliot Krop, "A $2/3$
   Bound for Vizing's Conjecture", arXiv:2607.01109, https://arxiv.org/abs/2607.01109. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2607_01109.Partition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limits of the Method, Exact Aggregate LP, and Counterexample to Strengthening

Formalizes Section 6 and the Concluding Remarks counterexample of
Mohsen Aliabadi and Elliot Krop, *A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`):
- normalized parameter box $0 < x_1 \le x_2 \le 1$, $0 < y_1 \le y_2 \le 1$,
- Proposition 6.1: $\min \Phi = 2/3$ on the box, attained at every
  $(p, 1/2, p, 1/2)$ with $0 < p \le 1/3$, and the five-constraint linear program at those
  points also has optimal value $2/3$,
- Remark 6.2: exact optimal value
  $\max\{r\gamma, \frac{r\gamma}{3} + \frac{(r+s)(2\gamma-\rho)}{3}\}$ of the aggregate linear
  program,
- Concluding Remarks counterexample (L912–922): $G = K_1$, $H = P_5$, $P = \{0, 4\}$ refuting
  $\gamma(G \mathbin{\square} H) \ge r\gamma(G) + \frac{s(2\gamma(G)-\rho(G))}{3}$.

## Main declarations

- `Papers.arxiv_2607_01109.ParameterBox` and `normalized_params_mem_parameterBox`
- `Papers.arxiv_2607_01109.boundEnvelopeHalf` and `boundEnvelope` (`\label{eq:norm18}`–
  `\label{eq:norm21}`)
- `Papers.arxiv_2607_01109.limits_envelope_min` (`\label{prop:limits}`, part 1)
- `Papers.arxiv_2607_01109.IsFullLPFeasible` and `limits_lp_optimal_value`
  (`\label{prop:limits}`, part 2)
- `Papers.arxiv_2607_01109.IsAggregateLPFeasible` and `aggregate_lp_exact_value`
- `Papers.arxiv_2607_01109.natural_strengthening_counterexample` (Concluding remarks,
  L912–922)

## Source correspondence

Corresponds to `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex`
(`arXiv:2607.01109`, Section 6 and Concluding remarks, lines 725–925):
- Normalized parameters (L727–738): `ParameterBox`, `normalized_params_mem_parameterBox`
- Equations `\label{eq:norm18}`–`\label{eq:norm21}` (L744–758): `boundEnvelopeHalf`,
  `boundEnvelope`
- `\label{prop:limits}` (L765–831): `limits_envelope_min`, `limits_lp_optimal_value`
- `\label{rem:lp-exact}` / `\label{eq:exact-lp}` (L833–866): `aggregate_lp_exact_value`
- Concluding remarks counterexample (L912–922): `natural_strengthening_counterexample`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01109

open SimpleGraph

/-! ### 1. Normalized Parameter Box and Envelope Function $\Phi$ -/

section EnvelopeLimits

/-- The normalized parameter box
$\{(x_1, x_2, y_1, y_2) \in \mathbb{R}^4 : 0 < x_1 \le x_2 \le 1,\; 0 < y_1 \le y_2 \le 1\}$. -/
def ParameterBox : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ 0 < p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1}

lemma mem_parameterBox_iff (x₁ x₂ y₁ y₂ : ℝ) :
    (x₁, x₂, y₁, y₂) ∈ ParameterBox ↔
      0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ 1 ∧ 0 < y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ 1 := by rfl

private lemma normalized_params_single {U : Type*} [Fintype U] [Nonempty U] (K : SimpleGraph U) :
    0 < (K.packingNumber : ℝ) / (K.dominationNumber : ℝ) ∧
      (K.packingNumber : ℝ) / (K.dominationNumber : ℝ) ≤
        (K.kPackingNumber 2 : ℝ) / (2 * (K.dominationNumber : ℝ)) ∧
      (K.kPackingNumber 2 : ℝ) / (2 * (K.dominationNumber : ℝ)) ≤ 1 := by
  have hρ1 : (1 : ℝ) ≤ (K.packingNumber : ℝ) := by
    exact_mod_cast K.one_le_packingNumber_of_nonempty
  have hγ1 : (1 : ℝ) ≤ (K.dominationNumber : ℝ) := by
    exact_mod_cast (K.one_le_packingNumber_of_nonempty.trans K.packingNumber_le_dominationNumber)
  have h2ρ : (2 : ℝ) * (K.packingNumber : ℝ) ≤ (K.kPackingNumber 2 : ℝ) := by
    exact_mod_cast K.mul_packingNumber_le_kPackingNumber 2
  have hρ2 : (K.kPackingNumber 2 : ℝ) ≤ 2 * (K.dominationNumber : ℝ) := by
    exact_mod_cast K.kPackingNumber_le_mul_dominationNumber 2
  have hγpos : (0 : ℝ) < (K.dominationNumber : ℝ) := by linarith
  refine ⟨div_pos (by linarith) hγpos, ?_, ?_⟩
  · rw [div_le_div_iff₀ hγpos (by linarith : (0 : ℝ) < 2 * (K.dominationNumber : ℝ))]
    nlinarith
  · rw [div_le_one (by linarith : (0 : ℝ) < 2 * (K.dominationNumber : ℝ))]
    exact hρ2

/-- For nonempty finite graphs $G$ and $H$, the normalized parameters
$(\rho(G)/\gamma(G), \rho^{\{2\}}(G)/(2\gamma(G)), \rho(H)/\gamma(H),
\rho^{\{2\}}(H)/(2\gamma(H)))$ lie in `ParameterBox`. -/
theorem normalized_params_mem_parameterBox {V W : Type*} [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G.packingNumber : ℝ) / (G.dominationNumber : ℝ),
      (G.kPackingNumber 2 : ℝ) / (2 * (G.dominationNumber : ℝ)),
      (H.packingNumber : ℝ) / (H.dominationNumber : ℝ),
      (H.kPackingNumber 2 : ℝ) / (2 * (H.dominationNumber : ℝ))) ∈ ParameterBox := by
  obtain ⟨hG1, hG2, hG3⟩ := normalized_params_single G
  obtain ⟨hH1, hH2, hH3⟩ := normalized_params_single H
  exact ⟨hG1, hG2, hG3, hH1, hH2, hH3⟩

/-- The one-sided maximum of the seven bound functions in equations (18)–(21) for
$(x_1, x_2, y_1, y_2)$ before symmetrizing with its mirror image. -/
noncomputable def boundEnvelopeHalf (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  max ((2 + y₁ - x₁) / 3)
    (max ((3 + y₁ - 2 * x₂ + x₂ * y₁) / 4)
      (max (x₁ + y₂ * (1 - x₁))
        (max ((2 - x₁) / 3)
          (max (3 / 4 - x₂ / 2)
            (max y₁ (1 / 2))))))

lemma boundEnvelopeHalf_def (x₁ x₂ y₁ y₂ : ℝ) :
    boundEnvelopeHalf x₁ x₂ y₁ y₂ =
      max ((2 + y₁ - x₁) / 3)
        (max ((3 + y₁ - 2 * x₂ + x₂ * y₁) / 4)
          (max (x₁ + y₂ * (1 - x₁))
            (max ((2 - x₁) / 3)
              (max (3 / 4 - x₂ / 2)
                (max y₁ (1 / 2)))))) := by rfl

/-- The envelope function $\Phi(x_1, x_2, y_1, y_2)$ equal to the maximum of all functions in
equations (18)–(21) and their mirror images under $(x_1, x_2) \leftrightarrow (y_1, y_2)$. -/
noncomputable def boundEnvelope (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  max (boundEnvelopeHalf p.1 p.2.1 p.2.2.1 p.2.2.2)
    (boundEnvelopeHalf p.2.2.1 p.2.2.2 p.1 p.2.1)

lemma boundEnvelope_def (x₁ x₂ y₁ y₂ : ℝ) :
    boundEnvelope (x₁, x₂, y₁, y₂) =
      max (boundEnvelopeHalf x₁ x₂ y₁ y₂) (boundEnvelopeHalf y₁ y₂ x₁ x₂) := by rfl

/-- **Proposition 6.1, part 1**: over `ParameterBox`,
$\min \Phi = \frac{2}{3}$, attained at every point $(p, \frac{1}{2}, p, \frac{1}{2})$ with
$0 < p \le \frac{1}{3}$. -/
theorem limits_envelope_min :
    IsLeast (boundEnvelope '' ParameterBox) (2 / 3 : ℝ) ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 / 3 →
        (p, (1 / 2 : ℝ), p, (1 / 2 : ℝ)) ∈ ParameterBox ∧
          boundEnvelope (p, (1 / 2 : ℝ), p, (1 / 2 : ℝ)) = 2 / 3 := by
  have hge : ∀ q : ℝ × ℝ × ℝ × ℝ, (2 / 3 : ℝ) ≤ boundEnvelope q := by
    rintro ⟨x₁, x₂, y₁, y₂⟩
    rw [boundEnvelope_def]
    have h1 : (2 + y₁ - x₁) / 3 ≤ boundEnvelopeHalf x₁ x₂ y₁ y₂ := le_max_left _ _
    have h2 : (2 + x₁ - y₁) / 3 ≤ boundEnvelopeHalf y₁ y₂ x₁ x₂ := le_max_left _ _
    rcases le_total x₁ y₁ with hxy | hyx
    · exact le_trans (by linarith) (h1.trans (le_max_left _ _))
    · exact le_trans (by linarith) (h2.trans (le_max_right _ _))
  have hattain : ∀ p : ℝ, 0 < p → p ≤ 1 / 3 →
      (p, (1 / 2 : ℝ), p, (1 / 2 : ℝ)) ∈ ParameterBox ∧
        boundEnvelope (p, (1 / 2 : ℝ), p, (1 / 2 : ℝ)) = 2 / 3 := by
    intro p hp0 hp3
    refine ⟨?_, ?_⟩
    · rw [mem_parameterBox_iff]
      refine ⟨hp0, by linarith, by norm_num, hp0, by linarith, by norm_num⟩
    · refine le_antisymm ?_ (hge _)
      rw [boundEnvelope_def, max_self, boundEnvelopeHalf_def]
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith)
        (max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by norm_num))))))
  refine ⟨⟨?_, ?_⟩, hattain⟩
  · obtain ⟨hmem, heq⟩ := hattain (1 / 3) (by norm_num) (le_refl _)
    exact ⟨(1 / 3, 1 / 2, 1 / 3, 1 / 2), hmem, heq⟩
  · rintro _ ⟨q, _, rfl⟩
    exact hge q

end EnvelopeLimits

/-! ### 2. Linear Programs of Proposition 6.1 and Remark 6.2 -/

section LinearPrograms

/-- Feasibility of $(a, b, w)$ for the five-constraint normalized linear program from
Proposition 6.1 (lines 803–810), obtained from Lemmas 3.4–3.7 with $\gamma(G) = \gamma(H) = 1$,
$\rho(G) = x_1$, $\rho^{\{2\}}(G) = 2x_2$. -/
def IsFullLPFeasible (x₁ x₂ r s a b w : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧
    r ≤ a + b ∧
    r * (1 - x₁ / 2) ≤ a + b / 2 ∧
    r * (1 - 2 * x₂ / 3) ≤ a + b / 3 ∧
    s * (1 - x₁ / 2) ≤ 3 / 2 * w + b / 2 ∧
    s * (1 - 2 * x₂ / 3) ≤ 4 / 3 * w + b / 3

lemma isFullLPFeasible_def (x₁ x₂ r s a b w : ℝ) :
    IsFullLPFeasible x₁ x₂ r s a b w =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧
        r ≤ a + b ∧
        r * (1 - x₁ / 2) ≤ a + b / 2 ∧
        r * (1 - 2 * x₂ / 3) ≤ a + b / 3 ∧
        s * (1 - x₁ / 2) ≤ 3 / 2 * w + b / 2 ∧
        s * (1 - 2 * x₂ / 3) ≤ 4 / 3 * w + b / 3) := by rfl

/-- **Proposition 6.1, part 2**: for every $0 < p \le \frac{1}{3}$, at
$(x_1, x_2, y_1, y_2) = (p, \frac{1}{2}, p, \frac{1}{2})$ with $r = p$ and $s = 1 - p$, the
five-constraint linear program has optimal value $\frac{2}{3}$. -/
theorem limits_lp_optimal_value {p : ℝ} (hp0 : 0 < p) (hp3 : p ≤ 1 / 3) :
    IsLeast {v : ℝ | ∃ a b w : ℝ,
      IsFullLPFeasible p (1 / 2) p (1 - p) a b w ∧ a + b + w = v} (2 / 3 : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine ⟨p - p ^ 2, p ^ 2, 2 / 3 * (1 - p) * (1 - p / 2) - p ^ 2 / 3, ?_, by ring⟩
    rw [isFullLPFeasible_def]
    refine ⟨by nlinarith, sq_nonneg p, by nlinarith, by linarith, by ring_nf; linarith,
      by nlinarith, by linarith, by nlinarith⟩
  · rintro v ⟨a, b, w, hfeas, rfl⟩
    rw [isFullLPFeasible_def] at hfeas
    obtain ⟨_, _, _, hc1, hc2, _, hc4, _⟩ := hfeas
    linarith

/-- Feasibility of $(a, b, w)$ for the aggregate linear program of Remark 6.2, using Lemmas 3.4,
3.5, (10), and (12). -/
def IsAggregateLPFeasible (γ ρ r s a b w : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧
    r * γ ≤ a + b ∧
    r * (γ - ρ / 2) ≤ a + b / 2 ∧
    s * (γ - ρ / 2) ≤ 3 / 2 * w + b / 2

lemma isAggregateLPFeasible_def (γ ρ r s a b w : ℝ) :
    IsAggregateLPFeasible γ ρ r s a b w =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ w ∧
        r * γ ≤ a + b ∧
        r * (γ - ρ / 2) ≤ a + b / 2 ∧
        s * (γ - ρ / 2) ≤ 3 / 2 * w + b / 2) := by rfl

/-- **Remark 6.2**: for $0 \le \rho \le \gamma$
and $r, s \ge 0$, the exact optimal value of the aggregate linear program is
$\max\left\{r\gamma,\; \frac{r\gamma}{3} + \frac{(r + s)(2\gamma - \rho)}{3}\right\}$. -/
theorem aggregate_lp_exact_value {γ ρ r s : ℝ} (hρ0 : 0 ≤ ρ) (hργ : ρ ≤ γ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IsLeast {v : ℝ | ∃ a b w : ℝ, IsAggregateLPFeasible γ ρ r s a b w ∧ a + b + w = v}
      (max (r * γ) (r * γ / 3 + (r + s) * (2 * γ - ρ) / 3)) := by
  refine ⟨?_, ?_⟩
  · by_cases hreg : r * ρ ≤ s * (2 * γ - ρ)
    · have hmax : max (r * γ) (r * γ / 3 + (r + s) * (2 * γ - ρ) / 3) =
          r * γ / 3 + (r + s) * (2 * γ - ρ) / 3 := max_eq_right (by linarith)
      rw [hmax]
      refine ⟨r * (γ - ρ), r * ρ, 2 / 3 * s * (γ - ρ / 2) - r * ρ / 3, ?_, by ring⟩
      rw [isAggregateLPFeasible_def]
      refine ⟨mul_nonneg hr (by linarith), mul_nonneg hr hρ0, by linarith,
        by linarith, by linarith, by linarith⟩
    · push Not at hreg
      have hmax : max (r * γ) (r * γ / 3 + (r + s) * (2 * γ - ρ) / 3) = r * γ :=
        max_eq_left (by linarith)
      rw [hmax]
      refine ⟨r * γ - s * (2 * γ - ρ), s * (2 * γ - ρ), 0, ?_, by ring⟩
      rw [isAggregateLPFeasible_def]
      have hγ : 0 ≤ γ := le_trans hρ0 hργ
      have hsub : r * ρ ≤ r * γ := mul_le_mul_of_nonneg_left hργ hr
      refine ⟨by linarith, mul_nonneg hs (by linarith), le_refl 0,
        by linarith, by linarith, by linarith⟩
  · rintro v ⟨a, b, w, hfeas, rfl⟩
    rw [isAggregateLPFeasible_def] at hfeas
    obtain ⟨_, _, hw, hc1, hc2, hc4⟩ := hfeas
    exact max_le (by linarith) (by linarith)

end LinearPrograms

/-! ### 3. Counterexample to the Natural Strengthening (Concluding Remarks) -/

section Counterexample

/-- On $P_5$ (`pathGraph 5`), the two endpoints $\{0, 4\}$ form a `2`-packing. -/
private lemma endpoints_isTwoPacking_pathGraph_five :
    (pathGraph 5).IsTwoPacking (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  rw [SimpleGraph.isTwoPacking_iff]
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  refine Set.disjoint_left.mpr fun w hwu hwv ↦ ?_
  rw [SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj] at hwu hwv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hne rfl
  · fin_cases w <;> simp at hwu hwv
  · fin_cases w <;> simp at hwu hwv
  · exact hne rfl

/-- On $P_5$, the leftover set outside $N_{P_5}[\{0, 4\}]$ is the middle vertex $\{2\}$. -/
private lemma leftoverRegion_pathGraph_five_endpoints :
    leftoverRegion (pathGraph 5) ({0, 4} : Finset (Fin 5)) = ({2} : Set (Fin 5)) := by
  ext w
  simp only [mem_leftoverRegion, SimpleGraph.mem_setClosedNeighborSet, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj]
  fin_cases w <;> decide

/-- The subset domination number of $\{2\}$ in $P_5$ is `1`. -/
private lemma subsetDominationNumber_pathGraph_five_two :
    (pathGraph 5).subsetDominationNumber ({2} : Set (Fin 5)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hdom : (pathGraph 5).IsSubsetDominatingSet ({2} : Set (Fin 5))
        (({2} : Finset (Fin 5)) : Set (Fin 5)) := by simp
    exact ((pathGraph 5).subsetDominationNumber_le_of_isSubsetDominatingSet hdom).trans_eq
      (Finset.card_singleton 2)
  · obtain ⟨D, hD, hDcard⟩ :=
      (pathGraph 5).exists_isSubsetDominatingSet_card_eq_subsetDominationNumber {2}
    rw [← hDcard]
    rcases (SimpleGraph.isSubsetDominatingSet_iff _ _ _).mp hD 2 rfl with h2 | ⟨d, hd, _⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_coe.mp h2⟩
    · exact Finset.card_pos.mpr ⟨d, Finset.mem_coe.mp hd⟩

/-- The domination number of $P_5$ is `2`. -/
private lemma dominationNumber_pathGraph_five : (pathGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (pathGraph 5).IsDominatingSet (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu ⊢
      fin_cases u
      · exact ⟨1, Or.inl rfl, by simp [SimpleGraph.pathGraph_adj]⟩
      · exact absurd (Or.inl rfl) hu
      · exact ⟨1, Or.inl rfl, by simp [SimpleGraph.pathGraph_adj]⟩
      · exact absurd (Or.inr rfl) hu
      · exact ⟨3, Or.inr rfl, by simp [SimpleGraph.pathGraph_adj]⟩
    exact ((pathGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨D, hD, hDcard⟩ := (pathGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hDcard]
    by_contra hlt
    have hle1 : D.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hDe : D = ∅ := Finset.card_eq_zero.mp h0
      subst hDe
      have h0d := (SimpleGraph.isDominatingSet_iff _ _).mp hD 0 (by simp)
      simp at h0d
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hall : ∀ u : Fin 5, u = v ∨ (pathGraph 5).Adj u v := by
        intro u
        by_cases huv : u = v
        · exact Or.inl huv
        · obtain ⟨w, hw, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hD u (by simpa using huv)
          have hweq : w = v := by simpa using hw
          exact Or.inr (hweq ▸ hadj)
      have hcheck : ∀ u : Fin 5, u = v ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val := fun u ↦ by
        simpa [SimpleGraph.pathGraph_adj] using hall u
      fin_cases v
      · have := hcheck 4; simp at this
      · have := hcheck 4; simp at this
      · have := hcheck 4; simp at this
      · have := hcheck 0; simp at this
      · have := hcheck 0; simp at this

/-- Isomorphism $K_1 \mathbin{\square} H \cong H$. -/
private def boxProdTopFinOneIso {W : Type*} (H : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin 1)) □ H) ≃g H where
  toEquiv :=
    { toFun := Prod.snd
      invFun := fun h ↦ (0, h)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    simp [SimpleGraph.boxProd_adj]

/-- **Concluding remarks counterexample (lines 912–922)**: for $G = K_1$ and $H = P_5$ with
$2$-packing $P = \{0, 4\}$, we have $r = 2$, $s = 1$, $\gamma(G \mathbin{\square} H) = 2$,
and the conjectured strengthening
$\gamma(G \mathbin{\square} H) \ge r\gamma(G) + \frac{s(2\gamma(G) - \rho(G))}{3}$ fails
strictly ($2 < 2 + \frac{1}{3}$). -/
theorem natural_strengthening_counterexample :
    let G : SimpleGraph (Fin 1) := ⊤
    let H : SimpleGraph (Fin 5) := pathGraph 5
    let P : Finset (Fin 5) := {0, 4}
    H.IsTwoPacking (P : Set (Fin 5)) ∧
      P.card = 2 ∧
      H.subsetDominationNumber (leftoverRegion H P) = 1 ∧
      (G □ H).dominationNumber = 2 ∧
      ((G □ H).dominationNumber : ℝ) <
        (P.card : ℝ) * (G.dominationNumber : ℝ) +
          (H.subsetDominationNumber (leftoverRegion H P) : ℝ) *
            (2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ)) / 3 := by
  dsimp only
  have hdomProd : ((⊤ : SimpleGraph (Fin 1)) □ pathGraph 5).dominationNumber = 2 := by
    rw [(boxProdTopFinOneIso (pathGraph 5)).dominationNumber_eq]
    exact dominationNumber_pathGraph_five
  have hP2 : ({0, 4} : Finset (Fin 5)).card = 2 := by decide
  have hs1 : (pathGraph 5).subsetDominationNumber
      (leftoverRegion (pathGraph 5) ({0, 4} : Finset (Fin 5))) = 1 := by
    rw [leftoverRegion_pathGraph_five_endpoints]
    exact subsetDominationNumber_pathGraph_five_two
  refine ⟨endpoints_isTwoPacking_pathGraph_five, hP2, hs1, hdomProd, ?_⟩
  rw [hdomProd, hP2, hs1, SimpleGraph.dominationNumber_top_fin 1,
    SimpleGraph.packingNumber_top_fin 1]
  norm_num

end Counterexample

end Papers.arxiv_2607_01109
