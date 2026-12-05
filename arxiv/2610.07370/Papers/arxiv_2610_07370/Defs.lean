module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Markov Recurrence for Coverage Depth

Formalizes the i.i.d. subspace coverage process over $V$: stopping times, expected coverage and
residual depths, subspace mass, spanning support, measurability and linear-equivalence invariance
on finite spaces, tail-sum formula, finiteness, Markov recurrence, quotient reduction, and
conditioning outside a subspace.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

section StreamHelpers
private def streamCons {V : Type*} (x : V) (ω : ℕ → V) : ℕ → V | 0 => x | n + 1 => ω n
/-- Equivalence splitting an infinite sequence into its head and shifted tail. -/
def headTailEquiv (V : Type*) : (ℕ → V) ≃ V × (ℕ → V) where
  toFun ω := (ω 0, fun n ↦ ω (n + 1))
  invFun p := streamCons p.1 p.2
  left_inv ω := by ext n; cases n <;> rfl
  right_inv _ := by ext <;> rfl
/-- Evaluation of `headTailEquiv`. -/
@[simp] theorem headTailEquiv_apply {V : Type*} (ω : ℕ → V) :
    headTailEquiv V ω = (ω 0, fun n ↦ ω (n + 1)) := by unfold headTailEquiv; rfl
/-- Zero index of `(headTailEquiv V).symm`. -/
@[simp] theorem headTailEquiv_symm_zero {V : Type*} (x : V) (ω : ℕ → V) :
    (headTailEquiv V).symm (x, ω) 0 = x := by unfold headTailEquiv streamCons; rfl
/-- Successor index of `(headTailEquiv V).symm`. -/
@[simp] theorem headTailEquiv_symm_succ {V : Type*} (x : V) (ω : ℕ → V) (n : ℕ) :
    (headTailEquiv V).symm (x, ω) (n + 1) = ω n := by unfold headTailEquiv streamCons; rfl
private lemma measurable_headTail_symm {V : Type*} [MeasurableSpace V] :
    Measurable (headTailEquiv V).symm := Measurable.of_eval fun
  | 0 => measurable_fst
  | k + 1 => (measurable_pi_apply k).comp measurable_snd
/-- `headTailEquiv` preserves the infinite product measure of `P.toMeasure`. -/
theorem measurePreserving_headTail {V : Type*} [MeasurableSpace V] (P : PMF V) :
    MeasurePreserving (headTailEquiv V) (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
      (P.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)) := by
  have hto : Measurable (headTailEquiv V) := Measurable.prodMk (measurable_pi_apply 0)
    (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1))
  have hmap : (P.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)).map
      (headTailEquiv V).symm = Measure.infinitePi fun _ : ℕ ↦ P.toMeasure := by
    classical
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply measurable_headTail_symm (.pi s.countable_toSet fun _ _ ↦ ht _)]
    let u := if 0 ∈ s then t 0 else Set.univ
    let s' := s.preimage Nat.succ Nat.succ_injective.injOn
    rw [show (headTailEquiv V).symm ⁻¹' ((s : Set ℕ).pi t) =
        u ×ˢ ((s' : Set ℕ).pi fun n ↦ t (n + 1)) by
      ext ⟨x, ω⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, u, s',
        Finset.mem_preimage]
      refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [by simpa using h 0 h0, trivial],
        fun n hn ↦ by simpa using h (n + 1) hn⟩, fun ⟨hx, hω⟩ n hn ↦ ?_⟩
      rcases n with _ | k <;> [rwa [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at hx; exact hω k hn],
      Measure.prod_prod, Measure.infinitePi_pi _ fun _ _ ↦ ht _]
    by_cases h0 : 0 ∈ s
    · rw [show u = t 0 from by simp [u, h0], show s = insert 0 (s'.image Nat.succ) by
        ext m; cases m <;> simp [s', h0], prod_insert (by simp),
        prod_image fun _ _ _ _ h ↦ Nat.succ_injective h]
    · rw [show u = Set.univ from by simp [u, h0], measure_univ, one_mul,
        show s = s'.image Nat.succ by ext m; cases m <;> simp [s', h0],
        prod_image fun _ _ _ _ h ↦ Nat.succ_injective h]
  refine ⟨hto, ?_⟩; conv_lhs => rw [← hmap, Measure.map_map hto measurable_headTail_symm]
  rw [show headTailEquiv V ∘ (headTailEquiv V).symm = id from
    funext (headTailEquiv V).apply_symm_apply, Measure.map_id]
end StreamHelpers

section CoverageProcess
variable (F : Type*) {V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
/-- Coverage stopping time $T(\omega)$: least $t \ge 1$ whose prefix spans $V$, or $\top$. -/
def coverageStoppingTime (ω : ℕ → V) : ℕ∞ := sInf ((Nat.cast : ℕ → ℕ∞) ''
  {t : ℕ | 1 ≤ t ∧ Submodule.span F (Set.range fun i : Fin t ↦ ω i) = ⊤})
/-- Definitional unfolding of `coverageStoppingTime`. -/
theorem coverageStoppingTime_def (ω : ℕ → V) : coverageStoppingTime F ω = sInf ((Nat.cast :
    ℕ → ℕ∞) '' {t : ℕ | 1 ≤ t ∧ Submodule.span F (Set.range fun i : Fin t ↦ ω i) = ⊤}) := by
  unfold coverageStoppingTime; rfl
/-- Residual stopping time from $W \le V$: least $t \ge 0$ with $W \sqcup \mathrm{span} = V$. -/
def subspaceStoppingTime (W : Submodule F V) (ω : ℕ → V) : ℕ∞ := sInf ((Nat.cast : ℕ → ℕ∞) ''
  {t : ℕ | W ⊔ Submodule.span F (Set.range fun i : Fin t ↦ ω i) = ⊤})
/-- Definitional unfolding of `subspaceStoppingTime`. -/
theorem subspaceStoppingTime_def (W : Submodule F V) (ω : ℕ → V) : subspaceStoppingTime F W ω =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | W ⊔ Submodule.span F (Set.range fun i : Fin t ↦
      ω i) = ⊤}) := by unfold subspaceStoppingTime; rfl
/-- Every coverage stopping time is at least `1`. -/
theorem one_le_coverageStoppingTime (ω : ℕ → V) : 1 ≤ coverageStoppingTime F ω :=
  coverageStoppingTime_def F ω ▸ le_sInf fun _ ⟨_, ⟨ht, _⟩, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr ht
private lemma zero_lt_subspaceStoppingTime {W : Submodule F V} (hW : W ≠ ⊤) (ω : ℕ → V) :
    (0 : ℕ∞) < subspaceStoppingTime F W ω :=
  lt_of_lt_of_le zero_lt_one (subspaceStoppingTime_def F W ω ▸ le_sInf fun
    | _, ⟨0, ht, rfl⟩ => absurd (by simpa [Set.range_eq_empty] using ht) hW
    | _, ⟨_ + 1, _, rfl⟩ => WithTop.coe_le_coe.mpr (Nat.succ_pos _))
/-- On any nontrivial space $V$, `coverageStoppingTime` agrees with `subspaceStoppingTime ⊥`. -/
theorem coverageStoppingTime_eq_subspaceStoppingTime_bot [Nontrivial V] (ω : ℕ → V) :
    coverageStoppingTime F ω = subspaceStoppingTime F (⊥ : Submodule F V) ω := by
  rw [coverageStoppingTime_def, subspaceStoppingTime_def]; congr 2; ext t
  simp only [Set.mem_ofPred_eq, bot_sup_eq]; refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases t with _ | t <;> [simp [Set.range_eq_empty] at h; exact Nat.succ_pos t]
/-- On a subsingleton space, `coverageStoppingTime` equals `1`. -/
theorem coverageStoppingTime_subsingleton [Subsingleton V] (ω : ℕ → V) :
    coverageStoppingTime F ω = 1 :=
  le_antisymm (coverageStoppingTime_def F ω ▸ sInf_le ⟨1, ⟨le_rfl, Subsingleton.elim _ ⊤⟩, rfl⟩)
    (one_le_coverageStoppingTime F ω)
/-- Starting from `⊤`, the residual stopping time is `0`. -/
@[simp] theorem subspaceStoppingTime_top (ω : ℕ → V) :
    subspaceStoppingTime F (⊤ : Submodule F V) ω = 0 :=
  le_antisymm (subspaceStoppingTime_def F ⊤ ω ▸ sInf_le ⟨0, by simp, rfl⟩) bot_le
/-- One-step Markov recursion for `subspaceStoppingTime` starting from $W \ne \top$. -/
theorem subspaceStoppingTime_cons {W : Submodule F V} (hW : W ≠ ⊤) (x : V) (ω : ℕ → V) :
    subspaceStoppingTime F W ((headTailEquiv V).symm (x, ω)) =
      1 + subspaceStoppingTime F (W ⊔ F ∙ x) ω := by
  rw [subspaceStoppingTime_def, subspaceStoppingTime_def]
  have hmem (t : ℕ) : W ⊔ Submodule.span F (Set.range fun i : Fin (t + 1) ↦
      (headTailEquiv V).symm (x, ω) i) =
      (W ⊔ F ∙ x) ⊔ Submodule.span F (Set.range fun i : Fin t ↦ ω i) := by
    rw [show (Set.range fun i : Fin (t + 1) ↦ (headTailEquiv V).symm (x, ω) i) =
        insert x (Set.range fun i : Fin t ↦ ω i) from by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.cases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i,
        fun h ↦ h.elim (fun hy ↦ ⟨0, by simp [hy]⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, by simp [hj]⟩⟩,
      Submodule.span_insert]; ac_rfl
  refine le_antisymm ?_ (le_sInf ?_)
  · rw [ENat.add_sInf]; refine le_iInf₂ ?_; rintro _ ⟨t, ht, rfl⟩
    change _ = ⊤ at ht; rw [← hmem t] at ht
    exact le_trans (sInf_le ⟨t + 1, ht, rfl⟩) (by simp [add_comm])
  · rintro _ ⟨_ | t, ht, rfl⟩
    · exact absurd (by simpa [Set.range_eq_empty] using ht) hW
    · change _ = ⊤ at ht; rw [hmem t] at ht
      rw [Nat.add_comm t 1, Nat.cast_add, Nat.cast_one]
      exact add_le_add le_rfl (sInf_le ⟨t, ht, rfl⟩)
private lemma map_eq_top_iff_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (M : Submodule F V) : M.map e.toLinearMap = ⊤ ↔ M = ⊤ := by
  rw [← (Submodule.map_top e.toLinearMap).trans (LinearMap.range_eq_top.mpr e.surjective),
    (Submodule.map_injective_of_injective e.injective).eq_iff]
private lemma span_range_linearMap {V' : Type*} [AddCommGroup V'] [Module F V']
    (f : V →ₗ[F] V') (ω : ℕ → V) (t : ℕ) : Submodule.span F (Set.range fun i : Fin t ↦ f (ω i)) =
      (Submodule.span F (Set.range fun i : Fin t ↦ ω i)).map f := by
  rw [Submodule.map_span, ← Set.range_comp]; rfl
/-- Linear equivalences preserve `coverageStoppingTime`. -/
theorem coverageStoppingTime_map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (ω : ℕ → V) : coverageStoppingTime F (e ∘ ω) = coverageStoppingTime F ω := by
  rw [coverageStoppingTime_def, coverageStoppingTime_def]; congr 2; ext t
  simp only [Set.mem_ofPred_eq]; change (1 ≤ t ∧ Submodule.span F (Set.range fun i : Fin t ↦
    e.toLinearMap (ω i)) = ⊤) ↔ _
  rw [span_range_linearMap, map_eq_top_iff_linearEquiv]
/-- Linear equivalences preserve `subspaceStoppingTime`. -/
theorem subspaceStoppingTime_map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (W : Submodule F V) (ω : ℕ → V) :
    subspaceStoppingTime F (W.map e.toLinearMap) (e ∘ ω) = subspaceStoppingTime F W ω := by
  rw [subspaceStoppingTime_def, subspaceStoppingTime_def]; congr 2; ext t
  simp only [Set.mem_ofPred_eq]; change (W.map e.toLinearMap ⊔
    Submodule.span F (Set.range fun i : Fin t ↦ e.toLinearMap (ω i)) = ⊤) ↔ _
  rw [span_range_linearMap, ← Submodule.map_sup, map_eq_top_iff_linearEquiv]
/-- Quotienting by $W \ne \top$ relates `subspaceStoppingTime` to `coverageStoppingTime`. -/
theorem subspaceStoppingTime_eq_coverageStoppingTime_mkQ {W : Submodule F V} (hW : W ≠ ⊤)
    (ω : ℕ → V) : subspaceStoppingTime F W ω = coverageStoppingTime F (W.mkQ ∘ ω) := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW
  rw [coverageStoppingTime_eq_subspaceStoppingTime_bot, subspaceStoppingTime_def,
    subspaceStoppingTime_def]; congr 2; ext t; simp only [Set.mem_ofPred_eq, bot_sup_eq]
  change _ ↔ Submodule.span F (Set.range fun i : Fin t ↦ W.mkQ (ω i)) = ⊤
  rw [span_range_linearMap]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Submodule.map_sup, Submodule.mkQ_map_self, LinearMap.range_eq_top.mpr W.mkQ_surjective]
      using congrArg (Submodule.map W.mkQ) h
  · simpa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm] using
      congrArg (Submodule.comap W.mkQ) h
/-- Expected coverage depth $\mathbb{E}[T]$ for i.i.d. draws from $P$ on $V$. -/
def coverageDepth (P : PMF V) : ℝ := (let : MeasurableSpace V := ⊤
  ∫⁻ ω, (coverageStoppingTime F ω).toENNReal ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)).toReal
/-- Definitional unfolding of `coverageDepth`. -/
theorem coverageDepth_def (P : PMF V) : coverageDepth F P = (let : MeasurableSpace V := ⊤; ∫⁻ ω,
    (coverageStoppingTime F ω).toENNReal ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)).toReal := by
  unfold coverageDepth; rfl
/-- Expected residual stopping time starting from $W \le V$. -/
def subspaceDepth (P : PMF V) (W : Submodule F V) : ℝ := (let : MeasurableSpace V := ⊤
  ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)).toReal
/-- Definitional unfolding of `subspaceDepth`. -/
theorem subspaceDepth_def (P : PMF V) (W : Submodule F V) : subspaceDepth F P W =
    (let : MeasurableSpace V := ⊤; ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)).toReal := by unfold subspaceDepth; rfl
/-- On a nontrivial space $V$, `coverageDepth F P = subspaceDepth F P ⊥`. -/
theorem coverageDepth_eq_subspaceDepth_bot [Nontrivial V] (P : PMF V) :
    coverageDepth F P = subspaceDepth F P (⊥ : Submodule F V) := by
  simp only [coverageDepth_def, subspaceDepth_def, coverageStoppingTime_eq_subspaceStoppingTime_bot]
/-- Total probability mass $p(W) = \sum_{x \in W} p(x)$ of a subspace $W \le V$. -/
def subspaceMass (P : PMF V) (W : Submodule F V) : ℝ :=
  ∑' x : V, (W : Set V).indicator (fun y ↦ (P y).toReal) x
/-- Definitional unfolding of `subspaceMass`. -/
theorem subspaceMass_def (P : PMF V) (W : Submodule F V) : subspaceMass F P W =
    ∑' x : V, (W : Set V).indicator (fun y ↦ (P y).toReal) x := by unfold subspaceMass; rfl
/-- Predicate stating that the support of $P$ spans $V$. -/
def SpanningSupport (P : PMF V) : Prop := Submodule.span F P.support = ⊤
/-- Definitional unfolding of `SpanningSupport`. -/
theorem spanningSupport_def (P : PMF V) :
    SpanningSupport F P = (Submodule.span F P.support = ⊤) := by unfold SpanningSupport; rfl
/-- Characterization of `SpanningSupport`. -/
@[simp] theorem spanningSupport_iff (P : PMF V) :
    SpanningSupport F P ↔ Submodule.span F P.support = ⊤ := by unfold SpanningSupport; rfl
end CoverageProcess

section SubspaceMassProps
private lemma tsum_pmf_toReal_eq_one {α : Type*} [Finite α] (P : PMF α) :
    ∑' x : α, (P x).toReal = 1 := by
  let := Fintype.ofFinite α; simpa [tsum_fintype, ENNReal.toReal_sum fun x _ ↦
    PMF.apply_ne_top P x] using congrArg ENNReal.toReal P.tsum_coe
private lemma toReal_tsum_indicator_pmf {α : Type*} [Finite α] (P : PMF α) (s : Set α) :
    (∑' x : α, s.indicator P x).toReal = ∑' x : α, s.indicator (fun y ↦ (P y).toReal) x := by
  classical
  let := Fintype.ofFinite α; simp only [tsum_fintype]
  rw [ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx, PMF.apply_ne_top P x]]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Every subspace mass is nonnegative. -/
theorem subspaceMass_nonneg (P : PMF V) (W : Submodule F V) : 0 ≤ subspaceMass F P W :=
  tsum_nonneg (Set.indicator_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
/-- Finite-sum form of `subspaceMass`. -/
theorem subspaceMass_eq_sum_filter [Fintype V] (P : PMF V) (W : Submodule F V)
    [DecidablePred (· ∈ W)] : subspaceMass F P W = ∑ x ∈ univ.filter (· ∈ W), (P x).toReal := by
  rw [subspaceMass_def, tsum_fintype, sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ W <;> simp [hx]
/-- Monotonicity of `subspaceMass`. -/
theorem subspaceMass_mono [Finite V] (P : PMF V) {U W : Submodule F V} (hUW : U ≤ W) :
    subspaceMass F P U ≤ subspaceMass F P W := by
  let := Fintype.ofFinite V; simp only [subspaceMass_def, tsum_fintype]
  exact sum_le_sum fun x _ ↦ Set.indicator_le_indicator_of_subset hUW (fun _ ↦ by positivity) x
/-- Every subspace mass is at most `1`. -/
theorem subspaceMass_le_one [Finite V] (P : PMF V) (W : Submodule F V) :
    subspaceMass F P W ≤ 1 := by
  let := Fintype.ofFinite V; rw [← tsum_pmf_toReal_eq_one P, subspaceMass_def, tsum_fintype,
    tsum_fintype]
  exact sum_le_sum fun x _ ↦ Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x
/-- Mass of the zero subspace equals `(P 0).toReal`. -/
@[simp] theorem subspaceMass_bot (P : PMF V) :
    subspaceMass F P (⊥ : Submodule F V) = (P 0).toReal := by
  rw [subspaceMass_def, tsum_eq_single (0 : V) fun x hx ↦ by simp [hx]]; simp
/-- Mass of the whole space equals `1`. -/
@[simp] theorem subspaceMass_top [Finite V] (P : PMF V) :
    subspaceMass F P (⊤ : Submodule F V) = 1 := by
  rw [subspaceMass_def, ← tsum_pmf_toReal_eq_one P]; simp
/-- Linear equivalences preserve `subspaceMass`. -/
theorem subspaceMass_map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (P : PMF V) (W : Submodule F V) :
    subspaceMass F (P.map e) (W.map e.toLinearMap) = subspaceMass F P W := by
  classical
  rw [subspaceMass_def, subspaceMass_def, ← e.toEquiv.tsum_eq]
  congr 1 with x; by_cases hx : x ∈ W <;> simp [hx, PMF.map_apply, e.injective.eq_iff]
/-- `W ⊔ span P.support = ⊤` iff every proper subspace containing `W` has mass `< 1`. -/
theorem sup_span_support_eq_top_iff_forall_subspaceMass_lt_one [Finite V]
    (P : PMF V) (W : Submodule F V) : W ⊔ Submodule.span F P.support = ⊤ ↔
      ∀ U : Submodule F V, W ≤ U → U ≠ ⊤ → subspaceMass F P U < 1 := by
  classical
  let := Fintype.ofFinite V; refine ⟨fun hsp U hWU hU ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨x, hxsupp, hxU⟩ := Set.not_subset.mp fun hsub ↦
      hU (top_unique (hsp ▸ sup_le hWU (Submodule.span_le.mpr hsub)))
    have hxpos := ENNReal.toReal_pos ((PMF.mem_support_iff P x).mp hxsupp) (PMF.apply_ne_top P x)
    have : subspaceMass F P U + (P x).toReal ≤ 1 := by
      rw [← tsum_pmf_toReal_eq_one P, subspaceMass_def, tsum_fintype, tsum_fintype,
        ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
        Set.indicator_of_notMem hxU, zero_add, add_comm]
      exact add_le_add_right (sum_le_sum fun y _ ↦
        Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) y) _
    linarith
  · by_contra hne; have h1 := hlt (W ⊔ Submodule.span F P.support) le_sup_left hne
    have hmass : subspaceMass F P (W ⊔ Submodule.span F P.support) = 1 := by
      rw [← tsum_pmf_toReal_eq_one P, subspaceMass_def]; congr 1 with x
      by_cases hx : P x = 0 <;> [simp [hx, Set.indicator_apply];
        rw [Set.indicator_of_mem (Submodule.mem_sup_right
          (Submodule.subset_span ((PMF.mem_support_iff P x).mpr hx)))]]
    linarith
/-- The support of $P$ spans $V$ iff every proper subspace $W \ne \top$ has mass $< 1$. -/
theorem spanningSupport_iff_forall_subspaceMass_lt_one [Finite V] (P : PMF V) :
    SpanningSupport F P ↔ ∀ W : Submodule F V, W ≠ ⊤ → subspaceMass F P W < 1 := by
  rw [spanningSupport_iff]; simpa [bot_sup_eq] using
    sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P ⊥
/-- Surjective linear maps preserve `SpanningSupport`. -/
theorem SpanningSupport.map_linearMap {V' : Type*} [AddCommGroup V'] [Module F V']
    {P : PMF V} (hP : SpanningSupport F P) {f : V →ₗ[F] V'} (hf : Function.Surjective f) :
    SpanningSupport F (P.map f) := by
  rw [spanningSupport_iff, PMF.support_map, ← Submodule.map_span, hP, Submodule.map_top,
    LinearMap.range_eq_top]; exact hf
end SubspaceMassProps

section MeasureAndRecurrence
/-- Every element of `ℕ∞` converts to `ℝ≥0∞` as the tail sum of indicator `1`s. -/
theorem enat_toENNReal_eq_tsum_lt (n : ℕ∞) :
    n.toENNReal = ∑' t : ℕ, if (t : ℕ∞) < n then (1 : ℝ≥0∞) else 0 := by
  cases n with
  | top =>
    rw [ENat.toENNReal_top, show (fun t : ℕ ↦ if (t : ℕ∞) < ⊤ then (1 : ℝ≥0∞) else 0) =
      fun _ ↦ 1 from funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_lt_top t) h]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := range m)]
    · rw [show (∑ t ∈ range m, if (t : ℕ∞) < m then (1 : ℝ≥0∞) else 0) = ∑ _ ∈ range m, 1 from
        sum_congr rfl fun t ht ↦ by simp [mem_range.mp ht]]; simp
    · exact fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (WithTop.coe_lt_coe.mp h) (mem_range.not.mp ht)
/-- Tail-sum identity for `ℕ∞`-valued functions whose strict upper level sets are measurable. -/
theorem lintegral_eq_tsum_meas_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℕ∞) (hT : ∀ t : ℕ, MeasurableSet {ω : Ω | (t : ℕ∞) < T ω}) :
    ∫⁻ ω, (T ω).toENNReal ∂μ = ∑' t : ℕ, μ {ω : Ω | (t : ℕ∞) < T ω} := by
  rw [show (fun ω ↦ (T ω).toENNReal) = fun ω ↦ ∑' t : ℕ,
      {ω' : Ω | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω from funext fun ω ↦ by
    rw [enat_toENNReal_eq_tsum_lt]; congr 1 with t; by_cases ht : (t : ℕ∞) < T ω <;> simp [ht],
    lintegral_tsum fun t ↦ (measurable_const.indicator (hT t)).aemeasurable]
  congr 1 with t; exact lintegral_indicator_one (hT t)
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- For finite $V$, $\{t < \mathrm{subspaceStoppingTime}\; F\; W\; \omega\}$ is measurable. -/
theorem measurableSet_lt_subspaceStoppingTime [Finite V] (W : Submodule F V) (t : ℕ) :
    let : MeasurableSpace V := ⊤
    MeasurableSet {ω : ℕ → V | (t : ℕ∞) < subspaceStoppingTime F W ω} := by
  let : MeasurableSpace V := ⊤; let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  suffices h : {ω : ℕ → V | (t : ℕ∞) < subspaceStoppingTime F W ω} =
      (fun ω (i : Fin t) ↦ ω i) ⁻¹' {v : Fin t → V | W ⊔ Submodule.span F (Set.range v) ≠ ⊤}
    from h ▸ (Measurable.of_eval fun i : Fin t ↦ measurable_pi_apply i.1)
      (Set.toFinite _).measurableSet
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun hlt htop ↦ absurd (subspaceStoppingTime_def F W ω ▸ sInf_le ⟨t, htop, rfl⟩)
    (not_le.mpr hlt), fun hne ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr t.lt_succ_self)
    (subspaceStoppingTime_def F W ω ▸ le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr ?_)⟩
  by_contra! hst; exact hne (top_unique (hs ▸ sup_le_sup_left (Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE (Nat.le_of_lt_succ hst) i, rfl⟩)) W))
/-- For finite $V$, $\{t < \mathrm{coverageStoppingTime}\; F\; \omega\}$ is measurable. -/
theorem measurableSet_lt_coverageStoppingTime [Finite V] (t : ℕ) :
    let : MeasurableSpace V := ⊤
    MeasurableSet {ω : ℕ → V | (t : ℕ∞) < coverageStoppingTime F ω} := by
  let : MeasurableSpace V := ⊤; rcases eq_or_ne t 0 with rfl | ht0
  · convert MeasurableSet.univ using 1; ext ω
    simpa using lt_of_lt_of_le zero_lt_one (one_le_coverageStoppingTime F ω)
  · rcases subsingleton_or_nontrivial V with _ | _
    · convert MeasurableSet.empty using 1; ext ω; simp [coverageStoppingTime_subsingleton, ht0]
    · simp_rw [coverageStoppingTime_eq_subspaceStoppingTime_bot]
      exact measurableSet_lt_subspaceStoppingTime (⊥ : Submodule F V) t
/-- Measurability of `subspaceStoppingTime F W` when $V$ is finite. -/
theorem measurable_subspaceStoppingTime [Finite V] (W : Submodule F V) :
    let : MeasurableSpace V := ⊤; Measurable (subspaceStoppingTime F W) := by
  let : MeasurableSpace V := ⊤; refine measurable_to_countable' fun x ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · convert MeasurableSet.iInter (measurableSet_lt_subspaceStoppingTime W) using 1
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h t ↦ h.symm ▸ WithTop.coe_lt_top t, fun hall ↦ by_contra fun hne ↦ by
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne; exact absurd (hm ▸ hall m) (lt_irrefl _)⟩
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hx; rcases n with _ | m
  · convert (measurableSet_lt_subspaceStoppingTime W 0).compl using 1; ext ω; simp
  convert (measurableSet_lt_subspaceStoppingTime W m).diff
    (measurableSet_lt_subspaceStoppingTime W (m + 1)) using 1
  ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
    not_lt]
  cases subspaceStoppingTime F W ω
  · exact iff_of_false WithTop.top_ne_coe fun h ↦ WithTop.top_ne_coe (top_unique h.2).symm
  · simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]; omega
/-- Measurability of `coverageStoppingTime F` when $V$ is finite. -/
theorem measurable_coverageStoppingTime [Finite V] :
    let : MeasurableSpace V := ⊤; Measurable (coverageStoppingTime F (V := V)) := by
  let : MeasurableSpace V := ⊤; rcases subsingleton_or_nontrivial V with _ | _
  · rw [show coverageStoppingTime F (V := V) = fun _ ↦ 1 from
      funext (coverageStoppingTime_subsingleton F)]; exact measurable_const
  · rw [show coverageStoppingTime F (V := V) = subspaceStoppingTime F ⊥ from
      funext (coverageStoppingTime_eq_subspaceStoppingTime_bot F)]
    exact measurable_subspaceStoppingTime (⊥ : Submodule F V)
/-- Measurability of `fun ω ↦ (subspaceStoppingTime F W ω).toENNReal` for finite $V$. -/
theorem measurable_toENNReal_subspaceStoppingTime [Finite V] (W : Submodule F V) :
    let : MeasurableSpace V := ⊤; Measurable (fun ω ↦ (subspaceStoppingTime F W ω).toENNReal) :=
  let : MeasurableSpace V := ⊤; Measurable.of_discrete.comp (measurable_subspaceStoppingTime W)
/-- Measurability of `fun ω ↦ (coverageStoppingTime F ω).toENNReal` for finite $V$. -/
theorem measurable_toENNReal_coverageStoppingTime [Finite V] :
    let : MeasurableSpace V := ⊤
    Measurable (fun ω : ℕ → V ↦ (coverageStoppingTime F ω).toENNReal) :=
  let : MeasurableSpace V := ⊤; Measurable.of_discrete.comp measurable_coverageStoppingTime
private lemma lintegral_infinitePi_pmf_map {α β : Type*} (P : PMF α) (f : α → β)
    (g : (ℕ → β) → ℝ≥0∞) (hg : let : MeasurableSpace β := ⊤; Measurable g) :
    (let : MeasurableSpace β := ⊤; ∫⁻ ω, g ω ∂(Measure.infinitePi fun _ : ℕ ↦
      (P.map f).toMeasure)) = (let : MeasurableSpace α := ⊤; ∫⁻ ω, g (f ∘ ω)
        ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)) := by
  let mα : MeasurableSpace α := ⊤; let mβ : MeasurableSpace β := ⊤
  have hf : Measurable f := fun _ _ ↦ trivial; dsimp only at hg ⊢
  simp_rw [(PMF.toMeasure_map f P hf).symm]
  rw [← Measure.infinitePi_map_pi (fun _ : ℕ ↦ P.toMeasure) fun _ ↦ hf]
  exact lintegral_map hg (Measurable.of_eval fun n ↦ hf.comp (measurable_pi_apply n))
/-- Linear equivalences preserve `coverageDepth` when $V$ is finite. -/
theorem coverageDepth_map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V'] [Finite V]
    (e : V ≃ₗ[F] V') (P : PMF V) : coverageDepth F (P.map e) = coverageDepth F P := by
  have : Finite V' := Finite.of_equiv V e.toEquiv
  rw [coverageDepth_def, coverageDepth_def,
    lintegral_infinitePi_pmf_map P e _ (measurable_toENNReal_coverageStoppingTime (F := F))]
  simp_rw [coverageStoppingTime_map_linearEquiv]
/-- Linear equivalences preserve `subspaceDepth` when $V$ is finite. -/
theorem subspaceDepth_map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V'] [Finite V]
    (e : V ≃ₗ[F] V') (P : PMF V) (W : Submodule F V) :
    subspaceDepth F (P.map e) (W.map e.toLinearMap) = subspaceDepth F P W := by
  have : Finite V' := Finite.of_equiv V e.toEquiv
  rw [subspaceDepth_def, subspaceDepth_def, lintegral_infinitePi_pmf_map P e _
    (measurable_toENNReal_subspaceStoppingTime (F := F) (W.map e.toLinearMap))]
  simp_rw [subspaceStoppingTime_map_linearEquiv]
/-- Expected residual stopping time from `⊤` is `0`. -/
@[simp] theorem subspaceDepth_top (P : PMF V) :
    subspaceDepth F P (⊤ : Submodule F V) = 0 := by rw [subspaceDepth_def]; simp
private lemma lintegral_pmf_toMeasure_discrete {α : Type*} [Finite α] (P : PMF α) (f : α → ℝ≥0∞) :
    (let : MeasurableSpace α := ⊤; ∫⁻ x, f x ∂P.toMeasure) = ∑' x : α, P x * f x := by
  let : MeasurableSpace α := ⊤; let : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let := Fintype.ofFinite α; rw [lintegral_fintype, tsum_fintype]
  exact sum_congr rfl fun x _ ↦ by rw [PMF.toMeasure_apply_singleton P x trivial, mul_comm]
private lemma meas_lt_subspaceStoppingTime_succ [Finite V] (P : PMF V)
    {W : Submodule F V} (hW : W ≠ ⊤) (t : ℕ) :
    (let : MeasurableSpace V := ⊤; (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
      {ω : ℕ → V | ((t + 1 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω}) = ∑' x : V, P x *
        (let : MeasurableSpace V := ⊤; (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)
          {ω : ℕ → V | (t : ℕ∞) < subspaceStoppingTime F (W ⊔ F ∙ x) ω}) := by
  let : MeasurableSpace V := ⊤; set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  let A := {p : V × (ℕ → V) | (t : ℕ∞) < subspaceStoppingTime F (W ⊔ F ∙ p.1) p.2}
  have hpre : (headTailEquiv V).symm ⁻¹'
      {ω : ℕ → V | ((t + 1 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω} = A := by
    ext ⟨x, ω⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, subspaceStoppingTime_cons F hW]
    rw [Nat.cast_add, Nat.cast_one, add_comm, ENat.add_lt_add_iff_left (by simp)]
  have hA : MeasurableSet A :=
    hpre ▸ measurable_headTail_symm (measurableSet_lt_subspaceStoppingTime W (t + 1))
  rw [show {ω : ℕ → V | ((t + 1 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω} = headTailEquiv V ⁻¹' A
      from by rw [← hpre]; ext ω; simp only [Set.mem_preimage]; rw [Equiv.symm_apply_apply],
    (measurePreserving_headTail P).measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
  exact lintegral_pmf_toMeasure_discrete P _
/-- Finiteness of `subspaceStoppingTime` integral when `W ⊔ span P.support = ⊤`. -/
theorem lintegral_subspaceStoppingTime_ne_top [Finite V] {P : PMF V} {W : Submodule F V}
    (hWsp : W ⊔ Submodule.span F P.support = ⊤) :
    (let : MeasurableSpace V := ⊤; ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)) ≠ ⊤ := by
  classical
  let : MeasurableSpace V := ⊤; let := Fintype.ofFinite V; have : Module.Finite F V := .of_finite
  set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  let ev (M : Submodule F V) (t : ℕ) := {ω : ℕ → V | (t : ℕ∞) < subspaceStoppingTime F M ω}
  let L (M : Submodule F V) := ∫⁻ ω, (subspaceStoppingTime F M ω).toENNReal ∂μ
  suffices h : ∀ d : ℕ, ∀ U : Submodule F V, Module.finrank F V - Module.finrank F U = d →
      U ⊔ Submodule.span F P.support = ⊤ → L U ≠ ⊤
    from h (Module.finrank F V - Module.finrank F W) W rfl hWsp
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro U _ hUsp; by_cases hU : U = ⊤
  · subst hU; simp [L]
  have := Submodule.finrank_lt hU
  have hih (x) (hxU : x ∉ U) : L (U ⊔ F ∙ x) ≠ ⊤ :=
    have := Submodule.finrank_sup_span_singleton hxU
    ih _ (by omega) _ rfl (top_unique (hUsp ▸ sup_le_sup_right le_sup_left _))
  let out := univ.filter (· ∉ U); let pU := subspaceMass F P U
  let A (M : Submodule F V) (t : ℕ) := (μ (ev M t)).toReal
  let S (M : Submodule F V) (N : ℕ) := ∑ t ∈ range N, A M t
  have hA_succ (t) : A U (t + 1) = pU * A U t + ∑ x ∈ out, (P x).toReal * A (U ⊔ F ∙ x) t := by
    dsimp [A, pU]; rw [meas_lt_subspaceStoppingTime_succ P hU t, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top P x) (measure_ne_top μ _),
      ← sum_filter_add_sum_filter_not (univ : Finset V) (· ∈ U), subspaceMass_eq_sum_filter,
      sum_mul]; simp_rw [ENNReal.toReal_mul]; congr 1
    exact sum_congr rfl fun x hx ↦ by rw [sup_eq_left.mpr
      ((Submodule.span_singleton_le_iff_mem x U).mpr (mem_filter.mp hx).2)]
  have hS_step (N) : S U (N + 1) = 1 + pU * S U N + ∑ x ∈ out, (P x).toReal * S (U ⊔ F ∙ x) N := by
    have h0 : A U 0 = 1 := by simp [A, show ev U 0 = Set.univ from
      Set.eq_univ_iff_forall.mpr (zero_lt_subspaceStoppingTime F hU)]
    dsimp [S]; rw [sum_range_succ', h0]; simp_rw [hA_succ, sum_add_distrib, ← mul_sum]
    rw [sum_comm]; simp_rw [← mul_sum]; ring
  have hS_le (x) (hxU : x ∉ U) (N) : S (U ⊔ F ∙ x) N ≤ (L (U ⊔ F ∙ x)).toReal := by
    dsimp only [S, A]; rw [← ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _]
    exact ENNReal.toReal_mono (hih x hxU) ((sum_le_tsum (range N)).trans_eq
      (lintegral_eq_tsum_meas_lt μ _ (measurableSet_lt_subspaceStoppingTime (U ⊔ F ∙ x))).symm)
  have hpU : pU < 1 :=
    (sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P U).mp hUsp U le_rfl hU
  let C := (1 - pU)⁻¹ * (1 + ∑ x ∈ out, (P x).toReal * (L (U ⊔ F ∙ x)).toReal)
  have hS_bdd (N : ℕ) : S U N ≤ C := by
    have h2 : S U N ≤ S U (N + 1) := by
      dsimp [S]; rw [sum_range_succ]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have h3 : ∑ x ∈ out, (P x).toReal * S (U ⊔ F ∙ x) N ≤
        ∑ x ∈ out, (P x).toReal * (L (U ⊔ F ∙ x)).toReal :=
      sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
        (hS_le x (mem_filter.mp hx).2 N) ENNReal.toReal_nonneg
    dsimp only [C]; rw [le_inv_mul_iff₀ (sub_pos.mpr hpU)]
    linarith [hS_step N, sub_mul 1 pU (S U N)]
  dsimp only [L]; rw [lintegral_eq_tsum_meas_lt μ _ (measurableSet_lt_subspaceStoppingTime U),
    ENNReal.tsum_eq_iSup_nat]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun N ↦ ?_)
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun t _ ↦ measure_ne_top μ _),
    ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _]; exact ENNReal.ofReal_le_ofReal (hS_bdd N)
/-- Finiteness of `subspaceStoppingTime` integral under `SpanningSupport F P`. -/
theorem lintegral_subspaceStoppingTime_ne_top_of_spanning [Finite V] {P : PMF V}
    (hP : SpanningSupport F P) (W : Submodule F V) :
    (let : MeasurableSpace V := ⊤; ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)) ≠ ⊤ :=
  lintegral_subspaceStoppingTime_ne_top (top_unique (by rw [← hP]; exact le_sup_right))
/-- Finiteness of `coverageStoppingTime` integral under `SpanningSupport F P`. -/
theorem lintegral_coverageStoppingTime_ne_top [Finite V] {P : PMF V}
    (hP : SpanningSupport F P) :
    (let : MeasurableSpace V := ⊤; ∫⁻ ω, (coverageStoppingTime F ω).toENNReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure)) ≠ ⊤ := by
  let : MeasurableSpace V := ⊤; rcases subsingleton_or_nontrivial V with _ | _
  · simp_rw [coverageStoppingTime_subsingleton]; simp
  · simp_rw [coverageStoppingTime_eq_subspaceStoppingTime_bot]
    exact lintegral_subspaceStoppingTime_ne_top_of_spanning hP ⊥
/-- One-step Markov recurrence for `subspaceDepth` (indicator `tsum` form). -/
theorem subspaceDepth_eq_one_add_tsum [Finite V] {P : PMF V} {W : Submodule F V}
    (hW : W ≠ ⊤) (hWsp : W ⊔ Submodule.span F P.support = ⊤) :
    subspaceDepth F P W = (1 - subspaceMass F P W)⁻¹ *
      (1 + ∑' x : V, (W : Set V)ᶜ.indicator
        (fun y ↦ (P y).toReal * subspaceDepth F P (W ⊔ F ∙ y)) x) := by
  classical
  let : MeasurableSpace V := ⊤; let := Fintype.ofFinite V
  set μ := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  have hne (U) (hWU : W ≤ U) : ∫⁻ ω, (subspaceStoppingTime F U ω).toENNReal ∂μ ≠ ⊤ :=
    lintegral_subspaceStoppingTime_ne_top (top_unique (hWsp ▸ sup_le_sup_right hWU _))
  have hcons : ∫⁻ ω, (subspaceStoppingTime F W ω).toENNReal ∂μ = ∑' x : V, P x * (1 +
      ∫⁻ ω, (subspaceStoppingTime F (W ⊔ F ∙ x) ω).toENNReal ∂μ) := by
    rw [lintegral_eq_tsum_meas_lt μ _ (measurableSet_lt_subspaceStoppingTime W),
      tsum_eq_zero_add' CompleteLattice.summable]
    simp_rw [show ∀ t : ℕ, μ {ω : ℕ → V | ((t + 1 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω} =
      ∑' x : V, P x * μ {ω : ℕ → V | (t : ℕ∞) < subspaceStoppingTime F (W ⊔ F ∙ x) ω} from
      fun t ↦ meas_lt_subspaceStoppingTime_succ P hW t]
    have h0 : {ω : ℕ → V | ((0 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ by simpa using zero_lt_subspaceStoppingTime F hW ω
    rw [tsum_comm, show μ {ω : ℕ → V | ((0 : ℕ) : ℕ∞) < subspaceStoppingTime F W ω} =
      ∑' x : V, P x * 1 by rw [h0, measure_univ]; simp_rw [mul_one]; exact P.tsum_coe.symm]
    simp_rw [ENNReal.tsum_mul_left, ← lintegral_eq_tsum_meas_lt μ _
      (measurableSet_lt_subspaceStoppingTime _)]
    rw [← tsum_add]; congr 1 with x; rw [mul_add, mul_one]
  replace hcons := congrArg ENNReal.toReal hcons
  rw [← subspaceDepth_def, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top
    (PMF.apply_ne_top P x) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hne _ le_sup_left⟩)]
    at hcons
  have hterm (x : V) : (P x * (1 + ∫⁻ ω, (subspaceStoppingTime F (W ⊔ F ∙ x) ω).toENNReal
      ∂μ)).toReal = (P x).toReal + (P x).toReal * subspaceDepth F P (W ⊔ F ∙ x) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top (hne _ le_sup_left),
      ENNReal.toReal_one, ← subspaceDepth_def, mul_add, mul_one]
  simp_rw [hterm, sum_add_distrib] at hcons
  rw [show ∑ x : V, (P x).toReal = 1 from by simpa [tsum_fintype] using tsum_pmf_toReal_eq_one P,
    ← sum_filter_add_sum_filter_not (univ : Finset V) (· ∈ W), sum_congr rfl fun x hx ↦ by
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x W).mpr (mem_filter.mp hx).2)],
    ← sum_mul, ← subspaceMass_eq_sum_filter,
    show (∑ x ∈ univ.filter (· ∉ W), (P x).toReal * subspaceDepth F P (W ⊔ F ∙ x)) = ∑' x : V,
        (W : Set V)ᶜ.indicator (fun y ↦ (P y).toReal * subspaceDepth F P (W ⊔ F ∙ y)) x from by
      rw [tsum_fintype, sum_filter]
      exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ W <;> simp [hx]] at hcons
  have hpW : 1 - subspaceMass F P W ≠ 0 := sub_ne_zero.mpr
    ((sup_span_support_eq_top_iff_forall_subspaceMass_lt_one P W).mp hWsp W le_rfl hW).ne'
  field_simp [hpW]; linarith
/-- One-step Markov recurrence for `subspaceDepth` over vectors outside $W$. -/
theorem subspaceDepth_eq_one_add [Fintype V] {P : PMF V} (hP : SpanningSupport F P)
    {W : Submodule F V} (hW : W ≠ ⊤) [DecidablePred (· ∈ W)] :
    subspaceDepth F P W = (1 - subspaceMass F P W)⁻¹ *
      (1 + ∑ x with x ∉ W, (P x).toReal * subspaceDepth F P (W ⊔ F ∙ x)) := by
  rw [subspaceDepth_eq_one_add_tsum hW (top_unique (by rw [← hP]; exact le_sup_right)),
    tsum_fintype, sum_filter]
  congr 2; exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ W <;> simp [hx]
/-- One-step Markov recurrence grouped over codimension-1 extensions $U \ge W$. -/
theorem subspaceDepth_eq_one_add_subspace [Fintype (Submodule F V)] [Finite V]
    {P : PMF V} (hP : SpanningSupport F P) {W : Submodule F V} (hW : W ≠ ⊤)
    [DecidablePred fun U : Submodule F V ↦ W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1] :
    subspaceDepth F P W = (1 - subspaceMass F P W)⁻¹ * (1 + ∑ U with W ≤ U ∧
      Module.finrank F U = Module.finrank F W + 1,
      (subspaceMass F P U - subspaceMass F P W) * subspaceDepth F P U) := by
  classical
  let := Fintype.ofFinite V; have : Module.Finite F V := Module.Finite.of_finite
  rw [subspaceDepth_eq_one_add hP hW]; congr 2
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun U : Submodule F V ↦ W ≤ U ∧
      Module.finrank F U = Module.finrank F W + 1) fun x hx ↦ mem_filter.mpr
    ⟨mem_univ _, le_sup_left, Submodule.finrank_sup_span_singleton (mem_filter.mp hx).2⟩]
  refine sum_congr rfl fun U hU ↦ ?_; rcases (mem_filter.mp hU).2 with ⟨hWU, hdimU⟩
  have hfib (x : V) : (x ∉ W ∧ W ⊔ F ∙ x = U) ↔ (x ∈ U ∧ x ∉ W) :=
    ⟨fun ⟨hxW, hUeq⟩ ↦ ⟨hUeq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), hxW⟩,
     fun ⟨hxU, hxW⟩ ↦ ⟨hxW, Submodule.eq_of_le_of_finrank_eq (sup_le hWU
       ((Submodule.span_singleton_le_iff_mem x U).mpr hxU))
       (by rw [Submodule.finrank_sup_span_singleton hxW, hdimU])⟩⟩
  rw [filter_filter, show univ.filter (fun x ↦ x ∉ W ∧ W ⊔ F ∙ x = U) =
      univ.filter (fun x ↦ x ∈ U ∧ x ∉ W) by ext x; simp [hfib],
    sum_congr rfl fun x hx ↦ by rw [((hfib x).mpr (mem_filter.mp hx).2).2], ← sum_mul,
    subspaceMass_eq_sum_filter P U, subspaceMass_eq_sum_filter P W,
    ← sum_filter_add_sum_filter_not (univ.filter (· ∈ U)) (· ∈ W), filter_filter, filter_filter,
    show univ.filter (fun x ↦ x ∈ U ∧ x ∈ W) = univ.filter (· ∈ W) by
      ext x; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h ↦ ⟨hWU h, h⟩⟩]
  ring
/-- Quotient reduction: for $W \ne \top$, residual depth equals coverage depth of `P.map W.mkQ`. -/
theorem subspaceDepth_eq_coverageDepth_map_mkQ [Finite V] {W : Submodule F V} (hW : W ≠ ⊤)
    (P : PMF V) : subspaceDepth F P W = coverageDepth F (P.map W.mkQ) := by
  have : Finite (V ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  rw [subspaceDepth_def, coverageDepth_def,
    lintegral_infinitePi_pmf_map P W.mkQ _ (measurable_toENNReal_coverageStoppingTime (F := F))]
  simp_rw [← subspaceStoppingTime_eq_coverageStoppingTime_mkQ F hW]
end MeasureAndRecurrence

section ConditioningOutside
private lemma tsum_indicator_add_compl {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) (W : Submodule F V) :
    (∑' x : V, (W : Set V).indicator P x) + (∑' x : V, (W : Set V)ᶜ.indicator P x) = 1 := by
  classical
  let := Fintype.ofFinite V; simp only [tsum_fintype, ← sum_add_distrib]
  simpa [tsum_fintype, show ∀ x : V, (W : Set V).indicator P x + (W : Set V)ᶜ.indicator P x =
    P x from fun x ↦ by by_cases hx : x ∈ W <;> simp [hx]] using P.tsum_coe
/-- Conditional distribution of $P$ given that the drawn vector lies outside $W$. -/
def condOutsidePMF (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (P : PMF V) (W : Submodule F V) (hW : subspaceMass F P W < 1) : PMF V :=
  ⟨fun x ↦ (W : Set V)ᶜ.indicator
      (fun y ↦ P y / (1 - ∑' z : V, (W : Set V).indicator P z)) x, by
    classical
    let := Fintype.ofFinite V; set q := 1 - ∑' z : V, (W : Set V).indicator P z
    have hsum := tsum_indicator_add_compl P W
    have hq : q = ∑' z : V, (W : Set V)ᶜ.indicator P z := ENNReal.sub_eq_of_eq_add_rev
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)) hsum.symm
    have hq0 : q ≠ 0 := fun hz ↦ hW.ne <| by
      rw [← hq, hz, add_zero] at hsum
      have h1 := congrArg ENNReal.toReal hsum
      rw [toReal_tsum_indicator_pmf, ← subspaceMass_def, ENNReal.toReal_one] at h1; exact h1
    suffices h : (∑ x : V, (W : Set V)ᶜ.indicator (fun y ↦ P y / q) x) = 1 from
      h ▸ hasSum_fintype _
    rw [show (∑ x : V, (W : Set V)ᶜ.indicator (fun y ↦ P y / q) x) =
        ∑ x : V, (W : Set V)ᶜ.indicator P x * q⁻¹ from sum_congr rfl fun x _ ↦ by
        by_cases hx : x ∈ W <;> simp [hx, div_eq_mul_inv], ← sum_mul, ← div_eq_mul_inv,
      show (∑ x : V, (W : Set V)ᶜ.indicator P x) = q by rw [hq, tsum_fintype]]
    exact ENNReal.div_self hq0 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)⟩
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- Definitional unfolding of `condOutsidePMF`. -/
theorem condOutsidePMF_def [Finite V] (P : PMF V) (W : Submodule F V)
    (hW : subspaceMass F P W < 1) : (condOutsidePMF F P W hW : V → ℝ≥0∞) = fun x ↦
      (W : Set V)ᶜ.indicator (fun y ↦ P y / (1 - ∑' z : V, (W : Set V).indicator P z)) x := by
  unfold condOutsidePMF; rfl
/-- `condOutsidePMF` vanishes on $W$. -/
@[simp] theorem condOutsidePMF_apply_mem [Finite V] (P : PMF V) (W : Submodule F V)
    (hW : subspaceMass F P W < 1) {x : V} (hx : x ∈ W) :
    condOutsidePMF F P W hW x = 0 := by rw [condOutsidePMF_def]; simp [hx]
/-- Evaluation of `condOutsidePMF` outside $W$. -/
theorem condOutsidePMF_apply_not_mem [Finite V] (P : PMF V) (W : Submodule F V)
    (hW : subspaceMass F P W < 1) {x : V} (hx : x ∉ W) : condOutsidePMF F P W hW x =
      P x / (1 - ∑' z : V, (W : Set V).indicator P z) := by rw [condOutsidePMF_def]; simp [hx]
/-- Real-valued probability under `condOutsidePMF` outside $W$. -/
theorem condOutsidePMF_toReal_apply_not_mem [Finite V] (P : PMF V) (W : Submodule F V)
    (hW : subspaceMass F P W < 1) {x : V} (hx : x ∉ W) :
    (condOutsidePMF F P W hW x).toReal = (P x).toReal / (1 - subspaceMass F P W) := by
  rw [condOutsidePMF_apply_not_mem P W hW hx, ENNReal.toReal_div, ENNReal.toReal_sub_of_le
    ((tsum_indicator_add_compl P W) ▸ le_self_add) ENNReal.one_ne_top, ENNReal.toReal_one,
    toReal_tsum_indicator_pmf, subspaceMass_def]
/-- `condOutsidePMF` assigns zero mass to $W$. -/
@[simp] theorem subspaceMass_condOutsidePMF [Finite V] (P : PMF V) (W : Submodule F V)
    (hW : subspaceMass F P W < 1) : subspaceMass F (condOutsidePMF F P W hW) W = 0 := by
  classical
  let := Fintype.ofFinite V; rw [subspaceMass_def, tsum_fintype]
  exact sum_eq_zero fun x _ ↦ by by_cases hx : x ∈ W <;> simp [hx]
/-- Mass of a larger subspace $U \ge W$ under `condOutsidePMF`. -/
theorem subspaceMass_condOutsidePMF_of_le [Finite V] (P : PMF V) {W U : Submodule F V}
    (hW : subspaceMass F P W < 1) (hWU : W ≤ U) : subspaceMass F (condOutsidePMF F P W hW) U =
      (subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W) := by
  classical
  let := Fintype.ofFinite V; simp_rw [subspaceMass_def, tsum_fintype]
  rw [← sum_sub_distrib, sum_div]; refine sum_congr rfl fun x _ ↦ ?_; by_cases hxU : x ∈ U
  · by_cases hxW : x ∈ W <;> simp [hxU, hxW, condOutsidePMF_toReal_apply_not_mem P W hW,
      subspaceMass_def, tsum_fintype]
  · simp [hxU, mt (fun h ↦ hWU h) hxU]
/-- Support of `condOutsidePMF` together with $W$ still spans $V$ when $P$'s support spans $V$. -/
theorem sup_span_support_condOutsidePMF [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    {W : Submodule F V} (hW : subspaceMass F P W < 1) :
    W ⊔ Submodule.span F (condOutsidePMF F P W hW).support = ⊤ := by
  rw [sup_span_support_eq_top_iff_forall_subspaceMass_lt_one]
  intro U hWU hU; rw [subspaceMass_condOutsidePMF_of_le P hW hWU, div_lt_one (sub_pos.mpr hW)]
  linarith [(spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP U hU]
/-- For $W = \perp$, `condOutsidePMF` retains `SpanningSupport`. -/
theorem spanningSupport_condOutsidePMF_bot [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (hbot : subspaceMass F P (⊥ : Submodule F V) < 1) :
    SpanningSupport F (condOutsidePMF F P (⊥ : Submodule F V) hbot) := by
  rw [spanningSupport_iff]; simpa [bot_sup_eq] using sup_span_support_condOutsidePMF hP hbot
/-- Pushing `condOutsidePMF` forward to $V \mathbin{/} W$ retains `SpanningSupport`. -/
theorem spanningSupport_map_mkQ_condOutsidePMF [Finite V] {P : PMF V}
    (hP : SpanningSupport F P) {W : Submodule F V} (hW : subspaceMass F P W < 1) :
    SpanningSupport F ((condOutsidePMF F P W hW).map W.mkQ) := by
  rw [spanningSupport_iff, PMF.support_map, ← Submodule.map_span]
  simpa [Submodule.map_sup, Submodule.mkQ_map_self, LinearMap.range_eq_top.mpr W.mkQ_surjective]
    using congrArg (Submodule.map W.mkQ) (sup_span_support_condOutsidePMF hP hW)
/-- Conditioning outside $W$ scales `subspaceDepth F P W` by `(1 - subspaceMass F P W)⁻¹`. -/
theorem subspaceDepth_eq_one_sub_inv_mul_condOutsidePMF [Finite V] {P : PMF V}
    (hP : SpanningSupport F P) {W : Submodule F V} (hW : W ≠ ⊤) :
    subspaceDepth F P W = (1 - subspaceMass F P W)⁻¹ * subspaceDepth F (condOutsidePMF F P W
      ((spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hW)) W := by
  classical
  let := Fintype.ofFinite V; have : Module.Finite F V := Module.Finite.of_finite
  have hlt := (spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hW
  set Q := condOutsidePMF F P W hlt
  suffices h : ∀ d : ℕ, ∀ U : Submodule F V, Module.finrank F V - Module.finrank F U = d → W ≤ U →
      subspaceDepth F P U = (1 - subspaceMass F P W)⁻¹ * subspaceDepth F Q U from
    h (Module.finrank F V - Module.finrank F W) W rfl le_rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro U _ hWU; by_cases hU : U = ⊤
  · subst hU; simp
  have hpW : 1 - subspaceMass F P W ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hpU : 1 - subspaceMass F P U ≠ 0 :=
    sub_ne_zero.mpr ((spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP U hU).ne'
  rw [subspaceDepth_eq_one_add_tsum hU (top_unique (by rw [← hP]; exact le_sup_right)),
    subspaceDepth_eq_one_add_tsum hU (top_unique ((sup_span_support_condOutsidePMF hP hlt) ▸
      sup_le_sup_right hWU _)), subspaceMass_condOutsidePMF_of_le P hlt hWU,
    show (∑' x : V, (U : Set V)ᶜ.indicator
        (fun y ↦ (Q y).toReal * subspaceDepth F Q (U ⊔ F ∙ y)) x) = ∑' x : V,
        (U : Set V)ᶜ.indicator (fun y ↦ (P y).toReal * subspaceDepth F P (U ⊔ F ∙ y)) x from
      congrArg tsum (funext fun x ↦ by
        by_cases hxU : x ∈ U
        · simp [hxU]
        · simp only [Set.indicator_of_mem (Set.mem_compl hxU)]
          rw [condOutsidePMF_toReal_apply_not_mem P W hlt (mt (fun h ↦ hWU h) hxU),
            ih _ (by have := Submodule.finrank_lt hU
                     have := Submodule.finrank_sup_span_singleton hxU; omega)
              (U ⊔ F ∙ x) rfl (hWU.trans le_sup_left), div_eq_mul_inv]; ring)]
  field_simp [hpW, hpU]; ring
/-- Special case of `subspaceDepth_eq_one_sub_inv_mul_condOutsidePMF` at $W = \perp$. -/
theorem coverageDepth_eq_one_sub_inv_mul_condOutsidePMF_bot [Finite V] [Nontrivial V] {P : PMF V}
    (hP : SpanningSupport F P) :
    coverageDepth F P = (1 - (P 0).toReal)⁻¹ *
      coverageDepth F (condOutsidePMF F P (⊥ : Submodule F V)
        ((spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP ⊥ bot_ne_top)) := by
  rw [coverageDepth_eq_subspaceDepth_bot, coverageDepth_eq_subspaceDepth_bot,
    subspaceDepth_eq_one_sub_inv_mul_condOutsidePMF hP bot_ne_top, subspaceMass_bot]
/-- Under `SpanningSupport F P`, `coverageDepth F P` is at least `1`. -/
theorem one_le_coverageDepth [Finite V] {P : PMF V} (hP : SpanningSupport F P) :
    1 ≤ coverageDepth F P := by
  let : MeasurableSpace V := ⊤; rw [coverageDepth_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (lintegral_coverageStoppingTime_ne_top hP)
    ((show (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) by simp).trans_le
      (lintegral_mono fun ω ↦ by simpa using ENat.toENNReal_mono (one_le_coverageStoppingTime F ω)))
/-- Under `SpanningSupport F P`, `coverageDepth F P` is strictly positive. -/
theorem coverageDepth_pos [Finite V] {P : PMF V} (hP : SpanningSupport F P) :
    0 < coverageDepth F P := lt_of_lt_of_le zero_lt_one (one_le_coverageDepth hP)
/-- Under `SpanningSupport F P`, `coverageDepth F P` is nonzero. -/
theorem coverageDepth_ne_zero [Finite V] {P : PMF V} (hP : SpanningSupport F P) :
    coverageDepth F P ≠ 0 := (coverageDepth_pos hP).ne'
end ConditioningOutside

end Papers.arxiv_2610_07370
