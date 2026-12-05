module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08706.MNP06

/-!
# Lower Bounds for 2-Hop Geometric Spanners on the Hypercube (`arXiv:2608.08706`, §3)

This module formalizes Section 3 and Theorem 1.2 of Krauthgamer–Petruschka (`arXiv:2608.08706`):

* **Lemma 3.1** (`lsh_from_two_hop_steiner_spanner`,
  `\label[lemma]{lem:LSH-to-2-hop-spanner-reduction}`): Reduction from any Steiner `2`-hop
  `t`-spanner of `({0, 1}^d, ‖·‖₁)` (and more generally `‖·‖_p`) to an `(r, 2 t r, p, 0)`-sensitive
  LSH family with `p ≥ (1 / 432) * (2^d / m)^2`.
* **Theorem 1.2** (`two_hop_hypercube_lower_bound`,
  `two_hop_hypercube_lower_bound_large_ratio`): Every Steiner `2`-hop `t`-spanner of `({0, 1}^d,
  ‖·‖₁)` has
  `Ω((2^d)^{1 + Ω(1/t)})` edges (and `(2^d)^{1 + Ω(1/t)}` edges for `d / t ≥ C₀`), together with
  the star-graph sharpness witness `exists_star_two_hop_spanner_lt_two_pow`.
* **Remark 3.2** (`two_hop_hypercube_lower_bound_lp`, `two_hop_hypercube_lower_bound_l2`,
  `\label[remark]{rem:lb-general-ell_p}`): Analogous lower bounds in `ℓ_p` (`1 ≤ p < ∞`) and the
  Euclidean (`p = 2`) `(2^d)^{1 + Ω(1/t^2)}` lower bound.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_08706

/-! ### 1. Lemma 3.1: Reduction from 2-Hop Steiner Spanners to LSH -/

universe u

section SpannerToLSH

/-- Short-neighbor set of a terminal `v` in `G` after deleting edges of weight `> thr` and adding
a self-loop at `v`. -/
private noncomputable def shortNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (thr : ℝ) (v : V) : Finset V := by
  classical
  exact insert v (Finset.univ.filter fun z : V ↦ G.Adj v z ∧ w v z ≤ thr)

private lemma mem_shortNeighbors_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (thr : ℝ) (v : V) : v ∈ shortNeighbors G w thr v := by
  classical
  exact Finset.mem_insert_self v _

private lemma card_shortNeighbors_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (thr : ℝ) (v : V) : 0 < (shortNeighbors G w thr v).card :=
  Finset.card_pos.mpr ⟨v, mem_shortNeighbors_self G w thr v⟩

private lemma card_shortNeighbors_le_degree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (thr : ℝ) (v : V) :
    (shortNeighbors G w thr v).card ≤ (by classical exact G.degree v) + 1 := by
  classical
  unfold shortNeighbors
  refine (Finset.card_insert_le _ _).trans ?_
  gcongr
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.mp hz).2.1

/-- Core reduction from a Steiner `2`-hop `t`-spanner of `hammingCubeSet p_exp d` (`1 ≤ p_exp < ∞`)
to an `(r, (2 * t) ^ p_exp.toReal * r, p, 0)`-sensitive LSH family on `hammingCubeSet 1 d`. -/
theorem lsh_from_two_hop_steiner_spanner_lp {p_exp : ℝ≥0∞} [Fact (1 ≤ p_exp)] (hp_top : p_exp ≠ ⊤)
    {d : ℕ} (hd : 1 ≤ d) {V : Type u} [Finite V] (ι : hammingCubeSet p_exp d ↪ V)
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ) {t r : ℝ} (ht : 0 < t) (hr : 1 ≤ r)
    (hsp : IsSteinerHopSpanner ι G w 2 t) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : Ω → hammingCubeSet 1 d → V) (p : ℝ),
      IsLSHFamily μ H r ((2 * t) ^ p_exp.toReal * r) p 0 ∧
      (1 / 432 : ℝ) * ((2 ^ d : ℝ) / (G.edgeFinset.card : ℝ)) ^ 2 ≤ p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hp1 : (1 : ℝ) ≤ p_exp.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p_exp)
  have hp_pos : 0 < p_exp.toReal := by linarith
  have hr_pos : 0 < r := by linarith
  let thr : ℝ := t * r ^ (1 / p_exp.toReal)
  let ιB : (Fin d → Bool) ↪ V := (hammingCubeEquiv p_exp d).toEmbedding.trans ι
  let N : (Fin d → Bool) → Finset V := fun u ↦ shortNeighbors G w thr (ιB u)
  have hNpos : ∀ u, 0 < (N u).card := fun u ↦ card_shortNeighbors_pos G w thr (ιB u)
  let shift : (Fin d → Bool) → (Fin d → Bool) → (Fin d → Bool) :=
    fun x u i ↦ xor (u i) (x i)
  let Fib : (Fin d → Bool) → Type u :=
    fun x ↦ ∀ u : Fin d → Bool, {z : V // z ∈ N (shift x u)}
  have : ∀ x, Fintype (Fib x) := fun x ↦ by dsimp only [Fib]; infer_instance
  let Ω : Type u := Σ x : Fin d → Bool, Fib x
  let mΩ : MeasurableSpace Ω := ⊤
  let pmfFun : Ω → ℝ≥0∞ := fun ⟨x, _⟩ ↦
    ((2 ^ d : ℝ≥0∞)⁻¹) * (∏ u : Fin d → Bool, ((N (shift x u)).card : ℝ≥0∞)⁻¹)
  have hfib_card : ∀ x, (Fintype.card (Fib x) : ℝ≥0∞) =
      ∏ u : Fin d → Bool, ((N (shift x u)).card : ℝ≥0∞) := fun x ↦ by
    have hc : Fintype.card (Fib x) = ∏ u : Fin d → Bool, (N (shift x u)).card := by
      rw [← Nat.card_eq_fintype_card]
      dsimp only [Fib]
      rw [Nat.card_pi]
      simp [Nat.card_eq_fintype_card]
    rw [hc, Nat.cast_prod]
  have hfib_nat_pos : ∀ x, 0 < Fintype.card (Fib x) := fun x ↦
    Fintype.card_pos_iff.mpr ⟨fun u ↦ ⟨ιB (shift x u), mem_shortNeighbors_self G w thr _⟩⟩
  have hfib_pos : ∀ x, (0 : ℝ≥0∞) < (Fintype.card (Fib x) : ℝ≥0∞) :=
    fun x ↦ Nat.cast_pos.mpr (hfib_nat_pos x)
  have hfib_ne_top : ∀ x, (Fintype.card (Fib x) : ℝ≥0∞) ≠ ⊤ := fun _ ↦ ENNReal.natCast_ne_top _
  have hpmf_sum : ∑ ω : Ω, pmfFun ω = 1 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ x : Fin d → Bool,
        ∑ _f : Fib x, pmfFun ⟨x, _f⟩ = (2 ^ d : ℝ≥0∞)⁻¹ := by
      intro x
      simp only [pmfFun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have hprod_inv : (∏ u : Fin d → Bool, ((N (shift x u)).card : ℝ≥0∞))⁻¹ =
          ∏ u : Fin d → Bool, ((N (shift x u)).card : ℝ≥0∞)⁻¹ :=
        ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)
      rw [mul_comm (Fintype.card (Fib x) : ℝ≥0∞), mul_assoc, ← hprod_inv,
        ← hfib_card x, ENNReal.mul_inv_cancel (hfib_pos x).ne' (hfib_ne_top x), mul_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  let D : PMF Ω := ⟨pmfFun, hpmf_sum ▸ hasSum_fintype pmfFun⟩
  let μ : Measure Ω := @PMF.toMeasure Ω mΩ D
  have hprob : @IsProbabilityMeasure Ω mΩ μ := @PMF.toMeasure.isProbabilityMeasure Ω mΩ D
  let H : Ω → hammingCubeSet 1 d → V :=
    fun ⟨x, step⟩ u ↦ (step ((hammingCubeEquiv 1 d).symm u)).val
  let m : ℕ := G.edgeFinset.card
  let n : ℕ := 2 ^ d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : n - 1 ≤ m := by
    have hconn := hsp.card_sub_one_le_edges
    simpa [n, m, Fintype.card_coe, card_hammingCubeSet] using hconn
  have hn_ge2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    simpa [n] using this
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let Δ : ℝ := (∑ v : Fin d → Bool, ((N v).card : ℝ)) / (n : ℝ)
  have hΔ_ge1 : 1 ≤ Δ := by
    rw [le_div_iff₀ hn_pos, one_mul]
    calc
      (n : ℝ) = ∑ _v : Fin d → Bool, (1 : ℝ) := by
        simp [n, Fintype.card_bool, Fintype.card_fin]
      _ ≤ ∑ v : Fin d → Bool, ((N v).card : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hNpos v
  have hΔ_le : Δ ≤ 4 * (m : ℝ) / (n : ℝ) := by
    have hsum_deg : ∑ v : Fin d → Bool, (N v).card ≤ 2 * m + n := by
      have h1 : ∑ v : Fin d → Bool, (N v).card ≤ ∑ v : Fin d → Bool, (G.degree (ιB v) + 1) :=
        Finset.sum_le_sum fun v _ ↦ by
          simpa using card_shortNeighbors_le_degree_add_one G w thr (ιB v)
      have h2 : ∑ v : Fin d → Bool, G.degree (ιB v) ≤ ∑ z : V, G.degree z := by
        rw [← Finset.sum_image (f := fun z ↦ G.degree z) (g := ιB)
          (fun a _ b _ h ↦ ιB.injective h)]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      have h3 : ∑ z : V, G.degree z = 2 * m := by
        dsimp only [m]
        convert SimpleGraph.sum_degrees_eq_twice_card_edges G
      have h4 : ∑ _v : Fin d → Bool, (1 : ℕ) = n := by
        simp [n, Fintype.card_bool, Fintype.card_fin]
      rw [Finset.sum_add_distrib, h4] at h1
      omega
    have hsum_r : ∑ v : Fin d → Bool, ((N v).card : ℝ) ≤ 2 * (m : ℝ) + (n : ℝ) := by
      exact_mod_cast hsum_deg
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
      have : n ≤ 2 * m := by omega
      exact_mod_cast this
    dsimp only [Δ]
    rw [div_le_div_iff_of_pos_right hn_pos]
    linarith
  let p_val : ℝ := (1 / 432 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2
  refine ⟨Ω, mΩ, μ, hprob, H, p_val, isLSHFamily_iff.mpr ⟨?_, ?_, ?_⟩,
    le_of_eq (by simp [p_val, n, m])⟩
  · intro _ _; trivial
  · intro u₁ u₂ hdist
    let u : Fin d → Bool := (hammingCubeEquiv 1 d).symm u₁
    let v : Fin d → Bool := (hammingCubeEquiv 1 d).symm u₂
    have hu₁ : hammingCubeEquiv 1 d u = u₁ := (hammingCubeEquiv 1 d).apply_symm_apply u₁
    have hv₂ : hammingCubeEquiv 1 d v = u₂ := (hammingCubeEquiv 1 d).apply_symm_apply u₂
    have hhd : (hammingDist u v : ℝ) ≤ r := by
      rw [← dist_hammingCubeEquiv_one d u v, hu₁, hv₂]
      exact hdist
    have hp_le_one : p_val ≤ 1 / 27 := by
      have h1 : (n : ℝ) / (m : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hm_rpos]
        exact_mod_cast (show n ≤ 2 * m by omega)
      have h2 : ((n : ℝ) / (m : ℝ)) ^ 2 ≤ 4 := by nlinarith [div_nonneg hn_pos.le hm_rpos.le]
      dsimp only [p_val]; linarith
    by_cases huv : u = v
    · have heq : u₁ = u₂ := by rw [← hu₁, ← hv₂, huv]
      subst heq
      have huniv : {ω : Ω | H ω u₁ = H ω u₁} = Set.univ := by ext ω; simp
      rw [huniv]
      have h1 : μ.real Set.univ = 1 := by simp [Measure.real_def]
      linarith
    · have hcommon : ∀ x : Fin d → Bool, ∃ z : V, z ∈ N (shift x u) ∧ z ∈ N (shift x v) := by
        intro x
        have hhd_shift : hammingDist (shift x u) (shift x v) = hammingDist u v := by
          simp only [hammingDist, shift]
          congr 1; ext i; cases u i <;> cases v i <;> cases x i <;> simp
        have hlp_dist :
            dist (hammingCubeEquiv p_exp d (shift x u)) (hammingCubeEquiv p_exp d (shift x v)) ≤
              r ^ (1 / p_exp.toReal) := by
          have hrpow :
              dist (hammingCubeEquiv p_exp d (shift x u))
                  (hammingCubeEquiv p_exp d (shift x v)) ^ p_exp.toReal ≤ r := by
            rw [dist_hammingCubeEquiv_rpow hp_top, hhd_shift]
            exact hhd
          calc
            dist (hammingCubeEquiv p_exp d (shift x u)) (hammingCubeEquiv p_exp d (shift x v))
                = (dist (hammingCubeEquiv p_exp d (shift x u))
                    (hammingCubeEquiv p_exp d (shift x v)) ^ p_exp.toReal) ^
                    (1 / p_exp.toReal) := by
                  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            _ ≤ r ^ (1 / p_exp.toReal) :=
                Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hrpow (by positivity)
        obtain ⟨q, -, hqlen, hqw⟩ :=
          hsp.exists_path (hammingCubeEquiv p_exp d (shift x u))
            (hammingCubeEquiv p_exp d (shift x v))
        have hqw_thr : walkWeight w q ≤ thr :=
          hqw.trans (mul_le_mul_of_nonneg_left hlp_dist ht.le)
        have hstep : ∀ {a b : V} (p : G.Walk a b),
            p.length ≤ 2 → walkWeight w p ≤ thr → a ≠ b →
            ∃ z ∈ shortNeighbors G w thr a, z ∈ shortNeighbors G w thr b := by
          intro a b p hplen hpw hab_ne
          cases p with
          | nil => exact (hab_ne rfl).elim
          | @cons _ c _ hac p' =>
            cases p' with
            | nil =>
              simp only [walkWeight_cons, walkWeight_nil, add_zero] at hpw
              refine ⟨b, ?_, mem_shortNeighbors_self G w thr b⟩
              exact Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hpw⟩)
            | @cons _ d' _ hcd p'' =>
              cases p'' with
              | nil =>
                simp only [walkWeight_cons, walkWeight_nil, add_zero] at hpw
                have hw1 : w a c ≤ thr := by linarith [hsp.weight_nonneg c b]
                have hw2 : w b c ≤ thr := by
                  rw [hsp.weight_symm b c]; linarith [hsp.weight_nonneg a c]
                refine ⟨c, ?_, ?_⟩
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hw1⟩)
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm, hw2⟩)
              | cons _ _ =>
                simp only [SimpleGraph.Walk.length_cons] at hplen
                omega
        have hne_end : ιB (shift x u) ≠ ιB (shift x v) := by
          intro hEq
          have hsh_eq : shift x u = shift x v := ιB.injective hEq
          apply huv
          funext i
          have := congrFun hsh_eq i
          dsimp only [shift] at this
          cases hx : x i <;> cases hu' : u i <;> cases hv' : v i <;>
            simp [hx, hu', hv'] at this ⊢
        exact hstep q hqlen hqw_thr hne_end
      have hprob_ge : ∀ x : Fin d → Bool,
          (∑ f : Fib x, if (f u).val = (f v).val then (pmfFun ⟨x, f⟩).toReal else 0) ≥
            ((n : ℝ)⁻¹) * (((N (shift x u)).card : ℝ) * ((N (shift x v)).card : ℝ))⁻¹ := by
        intro x
        obtain ⟨z₀, hz₀u, hz₀v⟩ := hcommon x
        let goodF : Finset (Fib x) :=
          Finset.univ.filter fun f : Fib x ↦ (f u).val = z₀ ∧ (f v).val = z₀
        have hconst : ∀ f : Fib x, (pmfFun ⟨x, f⟩).toReal =
            (n : ℝ)⁻¹ * (Fintype.card (Fib x) : ℝ)⁻¹ := by
          intro f
          dsimp only [pmfFun]
          have hprod_inv : (∏ w : Fin d → Bool, ((N (shift x w)).card : ℝ≥0∞))⁻¹ =
              ∏ w : Fin d → Bool, ((N (shift x w)).card : ℝ≥0∞)⁻¹ :=
            ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)
          rw [ENNReal.toReal_mul, ← hprod_inv, ← hfib_card x,
            ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          simp [n]
        have hgood_card : goodF.card * ((N (shift x u)).card * (N (shift x v)).card) =
            Fintype.card (Fib x) := by
          let eF : Fib x ≃
              ((∀ w : {w : Fin d → Bool // w ≠ u ∧ w ≠ v}, {z : V // z ∈ N (shift x w.val)}) ×
                ({z : V // z ∈ N (shift x u)} × {z : V // z ∈ N (shift x v)})) :=
            { toFun := fun f ↦ (fun w ↦ f w.val, (f u, f v))
              invFun := fun ⟨g, zu, zv⟩ w ↦
                if hwu : w = u then hwu ▸ zu
                else if hwv : w = v then hwv ▸ zv
                else g ⟨w, hwu, hwv⟩
              left_inv := fun f ↦ by
                funext w
                by_cases hwu : w = u
                · subst hwu; simp
                · by_cases hwv : w = v
                  · subst hwv; simp [hwu]
                  · simp [hwu, hwv]
              right_inv := fun ⟨g, zu, zv⟩ ↦ by
                refine Prod.ext (funext fun w ↦ ?_) (Prod.ext ?_ ?_)
                · simp [w.2.1, w.2.2]
                · simp
                · simp [Ne.symm huv] }
          have hgood_eq : goodF.card = Fintype.card
              (∀ w : {w : Fin d → Bool // w ≠ u ∧ w ≠ v}, {z : V // z ∈ N (shift x w.val)}) := by
            let eG : goodF ≃
                (∀ w : {w : Fin d → Bool // w ≠ u ∧ w ≠ v}, {z : V // z ∈ N (shift x w.val)}) :=
              { toFun := fun f w ↦ f.val w.val
                invFun := fun g ↦ ⟨fun w ↦
                  if hwu : w = u then hwu ▸ ⟨z₀, hz₀u⟩
                  else if hwv : w = v then hwv ▸ ⟨z₀, hz₀v⟩
                  else g ⟨w, hwu, hwv⟩, by
                    simp [goodF, Ne.symm huv]⟩
                left_inv := fun ⟨f, hf⟩ ↦ by
                  apply Subtype.ext
                  funext w
                  have hfu : (f u).val = z₀ := (Finset.mem_filter.mp hf).2.1
                  have hfv : (f v).val = z₀ := (Finset.mem_filter.mp hf).2.2
                  by_cases hwu : w = u
                  · subst hwu; simp only [↓reduceDIte]; exact Subtype.ext hfu.symm
                  · by_cases hwv : w = v
                    · subst hwv; simp only [hwu, ↓reduceDIte]; exact Subtype.ext hfv.symm
                    · simp [hwu, hwv]
                right_inv := fun g ↦ by
                  funext w; simp [w.2.1, w.2.2] }
            rw [← Fintype.card_coe]
            exact Fintype.card_congr eG
          rw [hgood_eq, Fintype.card_congr eF, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_coe, Fintype.card_coe]
        have hgood_le : ∑ f ∈ goodF, (pmfFun ⟨x, f⟩).toReal ≤
            ∑ f : Fib x, if (f u).val = (f v).val then (pmfFun ⟨x, f⟩).toReal else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_)
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)
          have h1 := (Finset.mem_filter.mp hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1.trans h1.2.symm⟩
        refine hgood_le.trans_eq' ?_
        simp_rw [hconst, Finset.sum_const, nsmul_eq_mul]
        have hfib_r : (Fintype.card (Fib x) : ℝ) =
            (goodF.card : ℝ) * (((N (shift x u)).card : ℝ) * ((N (shift x v)).card : ℝ)) := by
          exact_mod_cast hgood_card.symm
        have hNu : ((N (shift x u)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNpos _).ne'
        have hNv : ((N (shift x v)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNpos _).ne'
        have hGc : (goodF.card : ℝ) ≠ 0 := by
          intro h0
          have hcard0 : (Fintype.card (Fib x) : ℝ) = 0 := by rw [hfib_r, h0, zero_mul]
          have hpos : 0 < (Fintype.card (Fib x) : ℝ) := Nat.cast_pos.mpr (hfib_nat_pos x)
          linarith
        rw [hfib_r]
        field_simp [hn_pos.ne', hNu, hNv, hGc]
      let goodX : Finset (Fin d → Bool) :=
        Finset.univ.filter fun x ↦
          ((N (shift x u)).card : ℝ) ≤ 3 * Δ ∧ ((N (shift x v)).card : ℝ) ≤ 3 * Δ
      have hmarkov : ∀ a : Fin d → Bool,
          ((Finset.univ.filter fun x : Fin d → Bool ↦
              3 * Δ < ((N (shift x a)).card : ℝ)).card : ℝ) ≤
            (n : ℝ) / 3 := by
        intro a
        let bad := Finset.univ.filter fun x : Fin d → Bool ↦ 3 * Δ < ((N (shift x a)).card : ℝ)
        have hsum_shift : ∑ x : Fin d → Bool, ((N (shift x a)).card : ℝ) = Δ * (n : ℝ) := by
          let eS : (Fin d → Bool) ≃ (Fin d → Bool) :=
            { toFun := fun x ↦ shift x a
              invFun := fun x ↦ shift x a
              left_inv := fun x ↦ funext fun i ↦ by
                dsimp only [shift]; cases x i <;> cases a i <;> rfl
              right_inv := fun x ↦ funext fun i ↦ by
                dsimp only [shift]; cases x i <;> cases a i <;> rfl }
          rw [Fintype.sum_equiv eS (fun x ↦ ((N (shift x a)).card : ℝ))
            (fun y ↦ ((N y).card : ℝ)) (fun _ ↦ rfl)]
          dsimp only [Δ]
          exact (div_mul_cancel₀ _ hn_pos.ne').symm
        have h1 : (bad.card : ℝ) * (3 * Δ) ≤ ∑ x ∈ bad, ((N (shift x a)).card : ℝ) := by
          calc
            (bad.card : ℝ) * (3 * Δ) = ∑ _x ∈ bad, (3 * Δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ bad, ((N (shift x a)).card : ℝ) :=
              Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
        have h2 : ∑ x ∈ bad, ((N (shift x a)).card : ℝ) ≤ Δ * (n : ℝ) := by
          rw [← hsum_shift]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        have hΔ_pos : 0 < Δ := by linarith
        nlinarith
      have hgoodX_card : (n : ℝ) / 3 ≤ (goodX.card : ℝ) := by
        let badU := Finset.univ.filter fun x : Fin d → Bool ↦ 3 * Δ < ((N (shift x u)).card : ℝ)
        let badV := Finset.univ.filter fun x : Fin d → Bool ↦ 3 * Δ < ((N (shift x v)).card : ℝ)
        have hsub : (Finset.univ : Finset (Fin d → Bool)) ⊆ goodX ∪ (badU ∪ badV) := by
          intro x _
          by_cases hu' : ((N (shift x u)).card : ℝ) ≤ 3 * Δ
          · by_cases hv' : ((N (shift x v)).card : ℝ) ≤ 3 * Δ
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu', hv'⟩)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hv'⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hu'⟩))
        have hcard_le : n ≤ goodX.card + badU.card + badV.card := by
          have h1 := Finset.card_le_card hsub
          have h2 : (goodX ∪ (badU ∪ badV)).card ≤ goodX.card + (badU.card + badV.card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          have h3 : (Finset.univ : Finset (Fin d → Bool)).card = n := by
            simp [n, Fintype.card_bool, Fintype.card_fin]
          omega
        have hcard_r : (n : ℝ) ≤ (goodX.card : ℝ) + (badU.card : ℝ) + (badV.card : ℝ) := by
          exact_mod_cast hcard_le
        linarith [hmarkov u, hmarkov v]
      have hμ_eq : μ.real {ω : Ω | H ω u₁ = H ω u₂} =
          ∑ x : Fin d → Bool, ∑ f : Fib x,
            if (f u).val = (f v).val then (pmfFun ⟨x, f⟩).toReal else 0 := by
        have htoOuter : μ {ω : Ω | H ω u₁ = H ω u₂} =
            D.toOuterMeasure {ω : Ω | H ω u₁ = H ω u₂} :=
          @PMF.toMeasure_apply_eq_toOuterMeasure Ω mΩ D ⟨fun _ ↦ trivial⟩
            {ω : Ω | H ω u₁ = H ω u₂}
        rw [Measure.real_def, htoOuter, PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
        · rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
          have hiff : (H ⟨x, f⟩ u₁ = H ⟨x, f⟩ u₂) ↔ (f u).val = (f v).val := by rfl
          by_cases heq : (f u).val = (f v).val
          · simp only [Set.indicator, Set.mem_ofPred_eq, hiff.mpr heq, heq, ↓reduceIte]; rfl
          · simp [Set.indicator, (mt hiff.mp) heq, heq]
        · intro ω _
          by_cases h : H ω u₁ = H ω u₂ <;> simp [Set.indicator, h, D.apply_ne_top]
      rw [hμ_eq]
      have hΔ_pos : 0 < Δ := by linarith
      have h3Δ_pos : 0 < 3 * Δ := mul_pos (by norm_num) hΔ_pos
      have hstep_alg : ∀ (p0 Δ0 m0 n0 g0 : ℝ), 0 < Δ0 → 0 < m0 → 0 < n0 →
          p0 = (1 / 432 : ℝ) * (n0 / m0) ^ 2 → Δ0 ≤ 4 * m0 / n0 → n0 / 3 ≤ g0 →
          p0 ≤ g0 * (n0⁻¹ * ((3 * Δ0) * (3 * Δ0))⁻¹) := by
        intro p0 Δ0 m0 n0 g0 hΔ0 hm0 hn0 hp0 hΔle hg0
        have h3Δ0 : 0 < 3 * Δ0 := by linarith
        have hsq : (3 * Δ0) ^ 2 ≤ (3 * (4 * m0 / n0)) ^ 2 :=
          sq_le_sq' (by nlinarith) (by linarith)
        have h1 : p0 = (1 / 3 : ℝ) * (1 / (3 * (4 * m0 / n0)) ^ 2) := by
          rw [hp0]; field_simp [hm0.ne', hn0.ne']; ring
        have h2 : (1 / 3 : ℝ) * (1 / (3 * (4 * m0 / n0)) ^ 2) ≤
            (1 / 3 : ℝ) * (1 / (3 * Δ0) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (sq_pos_of_pos h3Δ0) hsq) (by norm_num)
        have h3 : (1 / 3 : ℝ) ≤ g0 * n0⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hn0]; linarith
        have h4 : (1 / 3 : ℝ) * (1 / (3 * Δ0) ^ 2) ≤ (g0 * n0⁻¹) * (1 / (3 * Δ0) ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (div_nonneg zero_le_one (sq_nonneg _))
        have h5 : (g0 * n0⁻¹) * (1 / (3 * Δ0) ^ 2) = g0 * (n0⁻¹ * ((3 * Δ0) * (3 * Δ0))⁻¹) := by
          ring
        linarith
      calc
        p_val ≤ (goodX.card : ℝ) * ((n : ℝ)⁻¹ * ((3 * Δ) * (3 * Δ))⁻¹) :=
          hstep_alg p_val Δ (m : ℝ) (n : ℝ) (goodX.card : ℝ) hΔ_pos hm_rpos hn_pos rfl hΔ_le
            hgoodX_card
        _ = ∑ _x ∈ goodX, ((n : ℝ)⁻¹ * ((3 * Δ) * (3 * Δ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ goodX,
              ((n : ℝ)⁻¹ * (((N (shift x u)).card : ℝ) * ((N (shift x v)).card : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have ⟨hxu, hxv⟩ := (Finset.mem_filter.mp hx).2
          have hpos_uv : 0 < ((N (shift x u)).card : ℝ) * ((N (shift x v)).card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr (hNpos _)) (Nat.cast_pos.mpr (hNpos _))
          exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (mul_pos h3Δ_pos h3Δ_pos) hpos_uv).mpr
              (mul_le_mul hxu hxv (Nat.cast_nonneg _) h3Δ_pos.le))
            (inv_nonneg.mpr hn_pos.le)
        _ ≤ ∑ x ∈ goodX, ∑ f : Fib x,
              if (f u).val = (f v).val then (pmfFun ⟨x, f⟩).toReal else 0 :=
          Finset.sum_le_sum fun x _ ↦ hprob_ge x
        _ ≤ ∑ x : Fin d → Bool, ∑ f : Fib x,
              if (f u).val = (f v).val then (pmfFun ⟨x, f⟩).toReal else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦
            Finset.sum_nonneg fun f _ ↦ by
              by_cases h : (f u).val = (f v).val
              · simp only [h, ↓reduceIte]; exact ENNReal.toReal_nonneg
              · simp only [h, ↓reduceIte, le_refl]
  · intro u₁ u₂ hfar
    let u : Fin d → Bool := (hammingCubeEquiv 1 d).symm u₁
    let v : Fin d → Bool := (hammingCubeEquiv 1 d).symm u₂
    have hu₁ : hammingCubeEquiv 1 d u = u₁ := (hammingCubeEquiv 1 d).apply_symm_apply u₁
    have hv₂ : hammingCubeEquiv 1 d v = u₂ := (hammingCubeEquiv 1 d).apply_symm_apply u₂
    have hempty : {ω : Ω | H ω u₁ = H ω u₂} = ∅ := by
      ext ⟨x, step⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hcol
      let z : V := (step u).val
      have hzu : z ∈ N (shift x u) := (step u).property
      have hzv : z ∈ N (shift x v) := by
        have hstep_eq : (step u).val = (step v).val := hcol
        change (step u).val ∈ N (shift x v)
        rw [hstep_eq]
        exact (step v).property
      have hwalk_u : ∃ p₁ : G.Walk (ιB (shift x u)) z, walkWeight w p₁ ≤ thr := by
        rcases Finset.mem_insert.mp hzu with hEq | hfilt
        · rw [hEq]
          exact ⟨SimpleGraph.Walk.nil, by rw [walkWeight_nil]; positivity⟩
        · have ⟨hadj, hw_le⟩ := (Finset.mem_filter.mp hfilt).2
          exact ⟨SimpleGraph.Walk.cons hadj .nil, by simpa using hw_le⟩
      have hwalk_v : ∃ p₂ : G.Walk z (ιB (shift x v)), walkWeight w p₂ ≤ thr := by
        rcases Finset.mem_insert.mp hzv with hEq | hfilt
        · rw [hEq]
          exact ⟨SimpleGraph.Walk.nil, by rw [walkWeight_nil]; positivity⟩
        · have ⟨hadj, hw_le⟩ := (Finset.mem_filter.mp hfilt).2
          exact ⟨SimpleGraph.Walk.cons hadj.symm .nil, by
            simp only [walkWeight_cons, walkWeight_nil, add_zero, hsp.weight_symm z _]
            exact hw_le⟩
      obtain ⟨p₁, hp₁⟩ := hwalk_u
      obtain ⟨p₂, hp₂⟩ := hwalk_v
      have hdist_lp : dist (hammingCubeEquiv p_exp d (shift x u))
          (hammingCubeEquiv p_exp d (shift x v)) ≤ 2 * thr := by
        have hlb := hsp.dist_le (hammingCubeEquiv p_exp d (shift x u))
          (hammingCubeEquiv p_exp d (shift x v)) (p₁.append p₂)
        have hlb' : dist (hammingCubeEquiv p_exp d (shift x u))
            (hammingCubeEquiv p_exp d (shift x v)) ≤ walkWeight w p₁ + walkWeight w p₂ :=
          hlb.trans_eq (walkWeight_append w p₁ p₂)
        linarith
      have hhd_shift : hammingDist (shift x u) (shift x v) = hammingDist u v := by
        simp only [hammingDist, shift]
        congr 1; ext i; cases u i <;> cases v i <;> cases x i <;> simp
      have hhd_le : (hammingDist u v : ℝ) ≤ (2 * t) ^ p_exp.toReal * r := by
        rw [← hhd_shift, ← dist_hammingCubeEquiv_rpow hp_top]
        calc
          dist (hammingCubeEquiv p_exp d (shift x u))
              (hammingCubeEquiv p_exp d (shift x v)) ^ p_exp.toReal
              ≤ (2 * thr) ^ p_exp.toReal :=
                Real.rpow_le_rpow dist_nonneg hdist_lp hp_pos.le
          _ = ((2 * t) * r ^ (1 / p_exp.toReal)) ^ p_exp.toReal := by dsimp only [thr]; ring_nf
          _ = (2 * t) ^ p_exp.toReal * (r ^ (1 / p_exp.toReal)) ^ p_exp.toReal :=
                Real.mul_rpow (by positivity) (by positivity)
          _ = (2 * t) ^ p_exp.toReal * r := by
                rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hdist1 : dist u₁ u₂ = (hammingDist u v : ℝ) := by
        rw [← hu₁, ← hv₂, dist_hammingCubeEquiv_one]
      linarith
    rw [hempty, measureReal_empty]

/-- **Lemma 3.1** (`main.tex:380-385`, `\label[lemma]{lem:LSH-to-2-hop-spanner-reduction}`):
Given a Steiner `2`-hop `t`-spanner of `({0, 1}^d, ‖·‖₁)` (`d ≥ 1`, `t > 0`) with `m` edges, for
every `r ≥ 1` there is an `(r, 2 t r, p, 0)`-sensitive LSH family on `({0, 1}^d, ‖·‖₁)` with
`p ≥ (1 / 432) * (2^d / m)^2`. -/
theorem lsh_from_two_hop_steiner_spanner {d : ℕ} (hd : 1 ≤ d) {V : Type u} [Finite V]
    (ι : hammingCubeSet 1 d ↪ V) (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ)
    {t r : ℝ} (ht : 0 < t) (hr : 1 ≤ r) (hsp : IsSteinerHopSpanner ι G w 2 t) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : Ω → hammingCubeSet 1 d → V) (p : ℝ),
      IsLSHFamily μ H r (2 * t * r) p 0 ∧
      (1 / 432 : ℝ) * ((2 ^ d : ℝ) / (G.edgeFinset.card : ℝ)) ^ 2 ≤ p := by
  simpa using lsh_from_two_hop_steiner_spanner_lp (p_exp := 1) ENNReal.one_ne_top hd ι G w ht hr hsp

end SpannerToLSH

/-! ### 2. Theorem 1.2 and Remark 3.2: Lower Bounds for 2-Hop Spanners -/

section MainLowerBounds

private theorem two_hop_lp_core_bound {p_exp : ℝ≥0∞} [Fact (1 ≤ p_exp)] (hp_top : p_exp ≠ ⊤)
    {d : ℕ} {t : ℝ} (ht : 1 ≤ t) (hdt : 16 * (2 * t) ^ p_exp.toReal ≤ (d : ℝ))
    {V : Type*} [Finite V] (ι : hammingCubeSet p_exp d ↪ V) (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : V → V → ℝ) (hsp : IsSteinerHopSpanner ι G w 2 t) :
    (1 / Real.sqrt 432) * (2 ^ d : ℝ) *
        Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal)) ≤ (G.edgeFinset.card : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p_exp.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p_exp)
  have hT_ge2 : (2 : ℝ) ≤ (2 * t) ^ p_exp.toReal := by
    calc
      (2 : ℝ) ≤ 2 * t := by linarith
      _ = (2 * t) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 * t) ^ p_exp.toReal := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
  have hT_pos : 0 < (2 * t) ^ p_exp.toReal := by linarith
  have hd_ge32 : 32 ≤ (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  let T : ℝ := (2 * t) ^ p_exp.toReal
  let k : ℕ := Nat.floor ((d : ℝ) / (16 * T))
  have h16T_ge1 : (1 : ℝ) ≤ (d : ℝ) / (16 * T) := (one_le_div (by positivity)).mpr hdt
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by simpa using h16T_ge1)
  let r : ℕ := 2 * k + 1
  have hr_odd : Odd r := ⟨k, rfl⟩
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hk_le : (k : ℝ) ≤ (d : ℝ) / (16 * T) := Nat.floor_le (by positivity)
  have hk_gt : (d : ℝ) / (16 * T) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one ((d : ℝ) / (16 * T))]
  have hr_ge : (d : ℝ) / (16 * T) ≤ (r : ℝ) := by
    have : (r : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : r = 2 * k + 1)
    linarith
  have hr_le : (r : ℝ) ≤ (d : ℝ) / (4 * T) := by
    have : (r : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : r = 2 * k + 1)
    have hdiv : (d : ℝ) / (4 * T) = 4 * ((d : ℝ) / (16 * T)) := by ring
    linarith
  have hTr_le : T * (r : ℝ) ≤ (d : ℝ) / 4 := by
    calc
      T * (r : ℝ) ≤ T * ((d : ℝ) / (4 * T)) := mul_le_mul_of_nonneg_left hr_le hT_pos.le
      _ = (d : ℝ) / 4 := by
        have hTne : T ≠ 0 := hT_pos.ne'
        field_simp [hTne]
  obtain ⟨Ω, _, μ, _, H, p, hLSH, hp_lb⟩ :=
    lsh_from_two_hop_steiner_spanner_lp hp_top hd1 ι G w (by linarith) hr_ge1 hsp
  have hR_lt : T * (r : ℝ) < (d : ℝ) / 2 := by linarith
  have hmnp := mnp_lsh_lower_bound hLSH hr_odd hR_lt
  rw [zero_add] at hmnp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hexp_inner : -(1 / (d : ℝ)) * ((d : ℝ) / 2 - T * (r : ℝ)) ^ 2 ≤ -((d : ℝ) / 16) := by
    have hdiff : (d : ℝ) / 4 ≤ (d : ℝ) / 2 - T * (r : ℝ) := by linarith
    have hsq : ((d : ℝ) / 4) ^ 2 ≤ ((d : ℝ) / 2 - T * (r : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hdiff
    have hmul : (1 / (d : ℝ)) * ((d : ℝ) / 4) ^ 2 ≤
        (1 / (d : ℝ)) * ((d : ℝ) / 2 - T * (r : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsimp : (1 / (d : ℝ)) * ((d : ℝ) / 4) ^ 2 = (d : ℝ) / 16 := by
      field_simp [hd_pos.ne']; ring
    linarith
  let u : ℝ := 2 * (r : ℝ) / (d : ℝ)
  have hu_le : u ≤ 1 / 4 := by
    dsimp only [u]
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]
    have : (r : ℝ) ≤ (d : ℝ) / 8 := hr_le.trans
      (div_le_div_of_nonneg_left hd_pos.le (by norm_num) (by linarith))
    linarith
  have htheta_ge : (r : ℝ) / (2 * (d : ℝ)) ≤ (Real.exp u - 1) / (Real.exp u + 1) := by
    have hnum : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hden : Real.exp u + 1 ≤ 4 := by
      have he : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hden_pos : 0 < Real.exp u + 1 := by positivity
    calc
      (r : ℝ) / (2 * (d : ℝ)) = u / 4 := by dsimp only [u]; ring
      _ ≤ (Real.exp u - 1) / 4 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ (Real.exp u - 1) / (Real.exp u + 1) :=
        div_le_div_of_nonneg_left (by linarith [show 0 ≤ u by dsimp only [u]; positivity])
          hden_pos hden
  have htheta_nn : 0 ≤ (Real.exp u - 1) / (Real.exp u + 1) := le_trans (by positivity) htheta_ge
  have hp_ub : p ≤ Real.exp (-(d : ℝ) / (512 * T)) := by
    calc
      p ≤ (Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - T * (r : ℝ)) ^ 2)) ^
            ((Real.exp u - 1) / (Real.exp u + 1)) := hmnp
      _ = Real.exp ((-(1 / (d : ℝ)) * ((d : ℝ) / 2 - T * (r : ℝ)) ^ 2) *
            ((Real.exp u - 1) / (Real.exp u + 1))) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-((d : ℝ) / 16) * ((Real.exp u - 1) / (Real.exp u + 1))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_inner htheta_nn)
      _ ≤ Real.exp (-((d : ℝ) / 16) * ((r : ℝ) / (2 * (d : ℝ)))) :=
            Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-((r : ℝ) / 32)) := by
            congr 1; field_simp [hd_pos.ne']; ring
      _ ≤ Real.exp (-(d : ℝ) / (512 * T)) :=
            Real.exp_le_exp.mpr (by
              have : -(d : ℝ) / (512 * T) = -(((d : ℝ) / (16 * T)) / 32) := by ring
              linarith)
  have hcomb : (1 / 432 : ℝ) * ((2 ^ d : ℝ) / (G.edgeFinset.card : ℝ)) ^ 2 ≤
      Real.exp (-(d : ℝ) / (512 * T)) := hp_lb.trans hp_ub
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
    have hconn := hsp.card_sub_one_le_edges
    rw [Fintype.card_coe, card_hammingCubeSet] at hconn
    have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd1
    have : 0 < G.edgeFinset.card := by omega
    exact Nat.cast_pos.mpr this
  have hsq : ((1 / Real.sqrt 432) * (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * T))) ^ 2 ≤
      (G.edgeFinset.card : ℝ) ^ 2 := by
    have h432 : (Real.sqrt 432) ^ 2 = 432 := Real.sq_sqrt (by norm_num)
    have hexp_sq : Real.exp ((d : ℝ) / (1024 * T)) ^ 2 = Real.exp ((d : ℝ) / (512 * T)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul : (1 / 432 : ℝ) * (2 ^ d : ℝ) ^ 2 * Real.exp ((d : ℝ) / (512 * T)) ≤
        (G.edgeFinset.card : ℝ) ^ 2 := by
      have hcomb' : ((1 / 432 : ℝ) * (2 ^ d : ℝ) ^ 2) / (G.edgeFinset.card : ℝ) ^ 2 ≤
          Real.exp (-(d : ℝ) / (512 * T)) := by
        rw [div_pow, ← mul_div_assoc] at hcomb
        exact hcomb
      have h1 : (1 / 432 : ℝ) * (2 ^ d : ℝ) ^ 2 ≤
          Real.exp (-(d : ℝ) / (512 * T)) * (G.edgeFinset.card : ℝ) ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hm_pos)).mp hcomb'
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((d : ℝ) / (512 * T))).le
      have hcancel : Real.exp (-(d : ℝ) / (512 * T)) * (G.edgeFinset.card : ℝ) ^ 2 *
          Real.exp ((d : ℝ) / (512 * T)) = (G.edgeFinset.card : ℝ) ^ 2 := by
        rw [mul_right_comm, ← Real.exp_add]
        have : -(d : ℝ) / (512 * T) + (d : ℝ) / (512 * T) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    calc
      ((1 / Real.sqrt 432) * (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * T))) ^ 2
          = (1 / (Real.sqrt 432) ^ 2) * (2 ^ d : ℝ) ^ 2 * Real.exp ((d : ℝ) / (1024 * T)) ^ 2 := by
            ring
      _ = (1 / 432 : ℝ) * (2 ^ d : ℝ) ^ 2 * Real.exp ((d : ℝ) / (512 * T)) := by
            rw [h432, hexp_sq]
      _ ≤ (G.edgeFinset.card : ℝ) ^ 2 := hmul
  exact le_of_sq_le_sq hsq hm_pos.le

/-- **Theorem 1.2** (`main.tex:255-260`):
Every Steiner `2`-hop `t`-spanner of the `d`-dimensional Hamming cube `({0, 1}^d, ‖·‖₁)`
(`d ≥ 1`, `t ≥ 1`) has at least `Ω((2^d)^{1 + Ω(1/t)})` edges (with explicit constants). -/
theorem two_hop_hypercube_lower_bound :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (d : ℕ), 1 ≤ d → ∀ (t : ℝ), 1 ≤ t →
      ∀ {V : Type*} [Finite V] (ι : hammingCubeSet 1 d ↪ V) (G : SimpleGraph V)
        [Fintype G.edgeSet] (w : V → V → ℝ),
        IsSteinerHopSpanner ι G w 2 t →
        c₁ * ((2 ^ d : ℝ) ^ (1 + c₂ / t)) ≤ (G.edgeFinset.card : ℝ) := by
  let c₂ : ℝ := 1 / (2048 * Real.log 2)
  let c₁ : ℝ := min (1 / Real.sqrt 432) (1 / (2 * Real.exp (1 / 64)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun d hd t ht V _ ι G _ w hsp ↦ ?_⟩
  have h2pow_eq : ((2 ^ d : ℝ) ^ (1 + c₂ / t)) =
      (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (2048 * t)) := by
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    rw [Real.rpow_add h2pos, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos h2pos, Real.log_pow]
    congr 1
    dsimp only [c₂]
    field_simp [hlog2_pos.ne', (show (t : ℝ) ≠ 0 by linarith)]
  rw [h2pow_eq]
  by_cases hdt : 32 * t ≤ (d : ℝ)
  · have hcore := two_hop_lp_core_bound (p_exp := 1) ENNReal.one_ne_top ht
      (by simpa [show (16 : ℝ) * (2 * t) = 32 * t by ring] using hdt) ι G w hsp
    simp only [ENNReal.toReal_one, Real.rpow_one] at hcore
    have h2048 : (d : ℝ) / (1024 * (2 * t)) = (d : ℝ) / (2048 * t) := by ring
    rw [h2048] at hcore
    have hc₁_le : c₁ ≤ 1 / Real.sqrt 432 := min_le_left _ _
    have hmul : c₁ * ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (2048 * t))) ≤
        (1 / Real.sqrt 432) * ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (2048 * t))) :=
      mul_le_mul_of_nonneg_right hc₁_le (by positivity)
    exact hmul.trans (by simpa [mul_assoc] using hcore)
  · have hdt_lt : (d : ℝ) < 32 * t := not_le.mp hdt
    have hconn := hsp.card_sub_one_le_edges
    rw [Fintype.card_coe, card_hammingCubeSet] at hconn
    have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd
    have hm_ge : (2 ^ d : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) := by
      have : 2 ^ d ≤ 2 * G.edgeFinset.card := by omega
      have hcast : (2 ^ d : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast this
      linarith
    have hexp_le : Real.exp ((d : ℝ) / (2048 * t)) ≤ Real.exp (1 / 64) :=
      Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 64)]
        linarith)
    have hc₁_le : c₁ ≤ 1 / (2 * Real.exp (1 / 64)) := min_le_right _ _
    calc
      c₁ * ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (2048 * t)))
          ≤ (1 / (2 * Real.exp (1 / 64))) * ((2 ^ d : ℝ) * Real.exp (1 / 64)) := by gcongr
      _ = (2 ^ d : ℝ) / 2 := by field_simp [(Real.exp_pos (1 / 64 : ℝ)).ne']
      _ ≤ (G.edgeFinset.card : ℝ) := hm_ge

/-- **Theorem 1.2 (large `d / t` regime, leading constant `1`)** (`main.tex:391-406`):
When `d / t` exceeds a universal constant `C₀`, every Steiner `2`-hop `t`-spanner of
`({0, 1}^d, ‖·‖₁)` has at least `(2^d)^{1 + c / t}` edges. -/
theorem two_hop_hypercube_lower_bound_large_ratio :
    ∃ C₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d : ℕ) (t : ℝ), 1 ≤ t → C₀ * t ≤ (d : ℝ) →
      ∀ {V : Type*} [Finite V] (ι : hammingCubeSet 1 d ↪ V) (G : SimpleGraph V)
        [Fintype G.edgeSet] (w : V → V → ℝ),
        IsSteinerHopSpanner ι G w 2 t →
        ((2 ^ d : ℝ) ^ (1 + c / t)) ≤ (G.edgeFinset.card : ℝ) := by
  let C₀ : ℝ := 4096 * Real.log 432
  let c : ℝ := 1 / (4096 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog432_pos : 0 < Real.log 432 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨C₀, hC₀_pos, c, hc_pos, fun d t ht hdt V _ ι G _ w hsp ↦ ?_⟩
  have hdt32 : 32 * t ≤ (d : ℝ) := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.log 432 := by
      have : Real.exp 1 ≤ 432 := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) this
    dsimp only [C₀] at hdt
    nlinarith
  have hcore := two_hop_lp_core_bound (p_exp := 1) ENNReal.one_ne_top ht
    (by simpa [show (16 : ℝ) * (2 * t) = 32 * t by ring] using hdt32) ι G w hsp
  simp only [ENNReal.toReal_one, Real.rpow_one] at hcore
  have h2pow_eq : ((2 ^ d : ℝ) ^ (1 + c / t)) =
      (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (4096 * t)) := by
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    rw [Real.rpow_add h2pos, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos h2pos, Real.log_pow]
    congr 1
    dsimp only [c]
    field_simp [hlog2_pos.ne', (show (t : ℝ) ≠ 0 by linarith)]
  rw [h2pow_eq]
  have habsorb : Real.exp ((d : ℝ) / (4096 * t)) ≤
      (1 / Real.sqrt 432) * Real.exp ((d : ℝ) / (2048 * t)) := by
    have hsqrt_eq : Real.sqrt 432 = Real.exp (Real.log 432 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 432)]
      congr 1; ring
    rw [one_div, hsqrt_eq, ← Real.exp_neg, ← Real.exp_add]
    gcongr
    have hdt' : Real.log 432 ≤ (d : ℝ) / (4096 * t) := by
      rw [le_div_iff₀ (by linarith)]
      dsimp only [C₀] at hdt
      linarith
    have hsplit : (d : ℝ) / (2048 * t) = (d : ℝ) / (4096 * t) + (d : ℝ) / (4096 * t) := by ring
    linarith
  calc
    (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (4096 * t))
        ≤ (2 ^ d : ℝ) * ((1 / Real.sqrt 432) * Real.exp ((d : ℝ) / (2048 * t))) :=
          mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = (1 / Real.sqrt 432) * (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * (2 * t))) := by
          have : (d : ℝ) / (2048 * t) = (d : ℝ) / (1024 * (2 * t)) := by ring
          rw [this]; ring
    _ ≤ (G.edgeFinset.card : ℝ) := hcore

/-- **Small-`d / t` sharpness witness for Theorem 1.2** (`main.tex:391-393`):
For every `d ≥ 1` and every `c > 0`, the star graph centered at `0^d` is a `2`-hop `(2 * d)`-spanner
of `({0, 1}^d, ‖·‖₁)` with `2^d - 1 < (2^d)^(1 + c / (2 * d))` edges. -/
theorem exists_star_two_hop_spanner_lt_two_pow {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ G : SimpleGraph (hammingCubeSet 1 d), ∃ _ : Fintype G.edgeSet,
      IsHopGeometricSpanner G 2 (2 * (d : ℝ)) ∧
      (G.edgeFinset.card : ℝ) < ((2 ^ d : ℝ) ^ (1 + c / (2 * (d : ℝ)))) := by
  classical
  let o : hammingCubeSet 1 d := hammingCubeEquiv 1 d (fun _ ↦ false)
  let G : SimpleGraph (hammingCubeSet 1 d) :=
    { Adj := fun u v ↦ (u = o ∧ v ≠ o) ∨ (v = o ∧ u ≠ o)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rw [isHopGeometricSpanner_iff_walk]
    intro u v
    by_cases huv : u = v
    · subst huv
      exact ⟨.nil, by simp, by simp⟩
    · have hdist_ge1 : (1 : ℝ) ≤ dist u v := by
        let u' := (hammingCubeEquiv 1 d).symm u
        let v' := (hammingCubeEquiv 1 d).symm v
        have hne' : u' ≠ v' := fun h ↦ huv ((hammingCubeEquiv 1 d).symm.injective h)
        have hhd_pos : 0 < hammingDist u' v' := hammingDist_pos.mpr hne'
        have hdeq : dist u v = (hammingDist u' v' : ℝ) := by
          rw [← (hammingCubeEquiv 1 d).apply_symm_apply u,
            ← (hammingCubeEquiv 1 d).apply_symm_apply v, dist_hammingCubeEquiv_one]
        rw [hdeq]
        exact_mod_cast hhd_pos
      have hdist_le_d : ∀ x : hammingCubeSet 1 d, dist x o ≤ (d : ℝ) := fun x ↦ by
        let x' := (hammingCubeEquiv 1 d).symm x
        have hdeq : dist x o = (hammingDist x' (fun _ ↦ false) : ℝ) := by
          rw [← (hammingCubeEquiv 1 d).apply_symm_apply x, dist_hammingCubeEquiv_one]
        rw [hdeq]
        exact_mod_cast (hammingDist_le_card_fintype (x := x') (y := fun _ ↦ false)).trans_eq
          (Fintype.card_fin d)
      by_cases huo : u = o
      · subst huo
        have hadj : G.Adj o v := Or.inl ⟨rfl, Ne.symm huv⟩
        refine ⟨SimpleGraph.Walk.cons hadj .nil, by simp, ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero]
        have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        nlinarith [dist_nonneg (x := o) (y := v)]
      · by_cases hvo : v = o
        · subst hvo
          have hadj : G.Adj u o := Or.inr ⟨rfl, huo⟩
          refine ⟨SimpleGraph.Walk.cons hadj .nil, by simp, ?_⟩
          simp only [walkWeight_cons, walkWeight_nil, add_zero]
          have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          nlinarith [dist_nonneg (x := u) (y := o)]
        · have h1 : G.Adj u o := Or.inr ⟨rfl, huo⟩
          have h2 : G.Adj o v := Or.inl ⟨rfl, hvo⟩
          refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil), by simp, ?_⟩
          simp only [walkWeight_cons, walkWeight_nil, add_zero]
          have hdo1 := hdist_le_d u
          have hdo2 := hdist_le_d v
          rw [dist_comm o v]
          nlinarith
  · have hcard_eq : G.edgeFinset.card = 2 ^ d - 1 := by
      have hbij : G.edgeFinset.card = (Finset.univ.erase o).card := by
        refine Finset.card_bij (fun e _ ↦ if e.out.1 = o then e.out.2 else e.out.1) ?_ ?_ ?_
        · intro e he
          have hadj : G.Adj e.out.1 e.out.2 := by
            rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
            exact SimpleGraph.mem_edgeFinset.mp he
          rw [Finset.mem_erase]
          split_ifs with h1
          · rcases hadj with ⟨_, hne⟩ | ⟨_, hne⟩
            · exact ⟨hne, Finset.mem_univ _⟩
            · exact (hne h1).elim
          · rcases hadj with ⟨heq, _⟩ | ⟨_, hne⟩
            · exact (h1 heq).elim
            · exact ⟨hne, Finset.mem_univ _⟩
        · intro e₁ he₁ e₂ he₂ heq
          have hrep : ∀ e ∈ G.edgeFinset,
              e = s(o, if e.out.1 = o then e.out.2 else e.out.1) := by
            intro e he
            have hadj : G.Adj e.out.1 e.out.2 := by
              rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
              exact SimpleGraph.mem_edgeFinset.mp he
            split_ifs with h1
            · conv_lhs => rw [← Sym2.mk_fst_out_snd_out e, h1]
            · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩
              · exact (h1 h).elim
              · conv_lhs => rw [← Sym2.mk_fst_out_snd_out e, h, Sym2.eq_swap]
          rw [hrep e₁ he₁, hrep e₂ he₂, heq]
        · intro v hv
          have hvo : v ≠ o := (Finset.mem_erase.mp hv).1
          refine ⟨s(o, v), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, hvo⟩), ?_⟩
          have hout := Sym2.mk_fst_out_snd_out s(o, v)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, hvo]
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_coe,
        card_hammingCubeSet]
    rw [hcard_eq]
    have h2ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hlt_pow : ((2 ^ d - 1 : ℕ) : ℝ) < (2 ^ d : ℝ) := by
      rw [Nat.cast_sub h2ge1]
      push_cast
      linarith
    have h2gt1 : (1 : ℝ) < (2 ^ d : ℝ) := by
      have : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd
      have : (2 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast this
      linarith
    have hexp_gt1 : (1 : ℝ) < 1 + c / (2 * (d : ℝ)) := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      linarith [div_pos hc (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
    calc
      ((2 ^ d - 1 : ℕ) : ℝ) < (2 ^ d : ℝ) := hlt_pow
      _ = (2 ^ d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (2 ^ d : ℝ) ^ (1 + c / (2 * (d : ℝ))) := Real.rpow_lt_rpow_of_exponent_lt h2gt1 hexp_gt1

/-- **Remark 3.2** (`main.tex:459-463`, `\label[remark]{rem:lb-general-ell_p}`):
For every `1 ≤ p < ∞`, every Steiner `2`-hop `t`-spanner of `({0, 1}^d, ‖·‖_p)` (`d ≥ 1`, `t ≥ 1`)
has at least `Ω_p((2^d)^{1 + Ω_p(1 / t^p)})` edges. -/
theorem two_hop_hypercube_lower_bound_lp {p_exp : ℝ≥0∞} [Fact (1 ≤ p_exp)] (hp_top : p_exp ≠ ⊤) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (d : ℕ), 1 ≤ d → ∀ (t : ℝ), 1 ≤ t →
      ∀ {V : Type*} [Finite V] (ι : hammingCubeSet p_exp d ↪ V) (G : SimpleGraph V)
        [Fintype G.edgeSet] (w : V → V → ℝ),
        IsSteinerHopSpanner ι G w 2 t →
        c₁ * ((2 ^ d : ℝ) ^ (1 + c₂ / t ^ p_exp.toReal)) ≤ (G.edgeFinset.card : ℝ) := by
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_exp.toReal := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₂ : ℝ := 1 / (1024 * (2 : ℝ) ^ p_exp.toReal * Real.log 2)
  let c₁ : ℝ := min (1 / Real.sqrt 432) (1 / (2 * Real.exp (1 / 64)))
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun d hd t ht V _ ι G _ w hsp ↦ ?_⟩
  have hT_eq : (2 * t) ^ p_exp.toReal = (2 : ℝ) ^ p_exp.toReal * t ^ p_exp.toReal :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h2pow_eq : ((2 ^ d : ℝ) ^ (1 + c₂ / t ^ p_exp.toReal)) =
      (2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal)) := by
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    rw [Real.rpow_add h2pos, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos h2pos, Real.log_pow, hT_eq]
    congr 1
    dsimp only [c₂]
    have htp_pos : 0 < t ^ p_exp.toReal := by positivity
    field_simp [hlog2_pos.ne', h2p_pos.ne', htp_pos.ne']
  rw [h2pow_eq]
  by_cases hdt : 16 * (2 * t) ^ p_exp.toReal ≤ (d : ℝ)
  · have hcore := two_hop_lp_core_bound hp_top ht hdt ι G w hsp
    have hc₁_le : c₁ ≤ 1 / Real.sqrt 432 := min_le_left _ _
    have hmul : c₁ * ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal))) ≤
        (1 / Real.sqrt 432) *
          ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal))) :=
      mul_le_mul_of_nonneg_right hc₁_le (by positivity)
    exact hmul.trans (by simpa [mul_assoc] using hcore)
  · have hdt_lt : (d : ℝ) < 16 * (2 * t) ^ p_exp.toReal := not_le.mp hdt
    have hconn := hsp.card_sub_one_le_edges
    rw [Fintype.card_coe, card_hammingCubeSet] at hconn
    have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd
    have hm_ge : (2 ^ d : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) := by
      have : 2 ^ d ≤ 2 * G.edgeFinset.card := by omega
      have hcast : (2 ^ d : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast this
      linarith
    have hT_pos : 0 < (2 * t) ^ p_exp.toReal := by positivity
    have hexp_le : Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal)) ≤ Real.exp (1 / 64) :=
      Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
        linarith)
    have hc₁_le : c₁ ≤ 1 / (2 * Real.exp (1 / 64)) := min_le_right _ _
    calc
      c₁ * ((2 ^ d : ℝ) * Real.exp ((d : ℝ) / (1024 * (2 * t) ^ p_exp.toReal)))
          ≤ (1 / (2 * Real.exp (1 / 64))) * ((2 ^ d : ℝ) * Real.exp (1 / 64)) := by gcongr
      _ = (2 ^ d : ℝ) / 2 := by field_simp [(Real.exp_pos (1 / 64 : ℝ)).ne']
      _ ≤ (G.edgeFinset.card : ℝ) := hm_ge

/-- **Euclidean `2`-hop spanner lower bound** (Abstract & Remark 3.2, recovering [HIS13]):
Every Steiner `2`-hop `t`-spanner of `({0, 1}^d, ‖·‖₂)` (`d ≥ 1`, `t ≥ 1`) has at least
`Ω((2^d)^{1 + Ω(1/t^2)})` edges. -/
theorem two_hop_hypercube_lower_bound_l2 :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (d : ℕ), 1 ≤ d → ∀ (t : ℝ), 1 ≤ t →
      ∀ {V : Type*} [Finite V] (ι : hammingCubeSet 2 d ↪ V) (G : SimpleGraph V)
        [Fintype G.edgeSet] (w : V → V → ℝ),
        IsSteinerHopSpanner ι G w 2 t →
        c₁ * ((2 ^ d : ℝ) ^ (1 + c₂ / t ^ 2)) ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ :=
    two_hop_hypercube_lower_bound_lp (p_exp := 2) ENNReal.ofNat_ne_top
  refine ⟨c₁, hc₁, c₂, hc₂, fun d hd t ht V _ ι G _ w hsp ↦ ?_⟩
  simpa using h d hd t ht ι G w hsp

/-- Non-degenerate joint non-vacuity witness for Theorem 1.2 and Lemma 3.1:
the complete graph on `({0, 1}^2, ‖·‖₁)` (4 vertices, 6 edges) is a Steiner `2`-hop `1`-spanner. -/
theorem nonvacuity_two_hop_hypercube :
    ∃ (G : SimpleGraph (hammingCubeSet 1 2)) (_ : Fintype G.edgeSet),
      IsSteinerHopSpanner (Function.Embedding.refl _) G dist 2 1 ∧ G.edgeFinset.card = 6 := by
  classical
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · refine IsHopGeometricSpanner.toSteiner ?_
    rw [isHopGeometricSpanner_iff_walk]
    intro u v
    by_cases huv : u = v
    · subst huv; exact ⟨.nil, by simp, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons huv .nil, by simp, by simp⟩
  · rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, card_hammingCubeSet]
    decide

end MainLowerBounds

end Papers.arxiv_2608_08706
