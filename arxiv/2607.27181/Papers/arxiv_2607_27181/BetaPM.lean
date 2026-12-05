module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Randomized
public import Papers.arxiv_2607_27181.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# β-Partial Matching Classical Protocol and Quantum Linear Operator (`arXiv:2607.27181`)

This module formalizes both the classical communication-complexity upper bound and the quantum
linear decoding operator for the `β`-Partial Matching (`βPM`) problem from
Mazzoncini–Defienne–Alléaume–Gigan (`arXiv:2607.27181`) under standard Lean axioms.

## Main results

* `betaPMProtocol`, `betaPM_classical_protocol_error_le` (Main text Theorem 1,
  `main.tex:251-259`): explicit `d`-bit one-way public-coin protocol solving the `n`-dimensional
  `βPM` problem (with `m = β n ≥ 1`, `2m ≤ n`, `d ≤ n`) on every valid input with error
  probability at most `epsBetaPM n m d`.
* `betaPMCslibPublicCoin`, `betaPM_cslib_publicCoin_solves`: realization inside
  `Cslib.Communication.PublicCoin` with tree depth at most `d + 1`.
* `betaPMOperator_mulVec_H_norm_sq`, `betaPMOperator_mulVec_V_norm_sq`,
  `betaPMOperator_intensities_of_eq`, `betaPMOperator_intensities_of_neg`
  (Supplementary Material §2, `main.tex:821-896`): exact action of Bob's linear decoding operator
  `L_{βPM}(M, ω) = P^(ω) H P^(M)` on Alice's coherent-state amplitude vector and exact `H`/`V`
  detection-region intensities.
* `betaPM_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness (`n = 4`,
  `m = 2`, `d = 2`).
-/

public section

namespace Papers.arxiv_2607_27181

open Cslib Cslib.Communication Cslib.Probability MeasureTheory ProbabilityTheory

/-! ### Classical `βPM` protocol construction (Theorem 1, `main.tex:251-259`) -/

/-- Public-coin sample space for the classical `βPM` protocol: a uniformly random `d`-element
subset `S ⊆ Fin n` together with a fair tie-breaking coin `b : Bool`. -/
abbrev BetaPMCoin (n d : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = d} × Bool

/-- Nonemptiness of the `d`-subset space whenever `d ≤ n`. -/
theorem nonempty_betaPMCoin {n d : ℕ} (hd : d ≤ n) : Nonempty (BetaPMCoin n d) := by
  have hcard : 0 < (Finset.powersetCard d (Finset.univ : Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hd
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_powersetCard] at hS
  exact ⟨(⟨S, hS.2⟩, false)⟩

/-- Uniform public-coin distribution over `BetaPMCoin n d` for `d ≤ n`. -/
noncomputable def betaPMCoinPMF (n d : ℕ) (hd : d ≤ n) : PMF (BetaPMCoin n d) :=
  @PMF.uniformOfFintype (BetaPMCoin n d) _ (nonempty_betaPMCoin hd)

/-- Alice's `d`-bit message in the classical `βPM` protocol: the bits of `x` restricted to the
publicly sampled `d`-element subset `S`, ordered increasingly. -/
def betaPMAlice {n d : ℕ} (c : BetaPMCoin n d) (x : BitString n) : BitString d :=
  fun i ↦ x (c.1.1.orderEmbOfFin c.1.2 i)

/-- Bob's local decoder in the classical `βPM` protocol: if some matched edge `(i_r, j_r)` lies
completely inside `S`, Bob computes `x_{i_r} ⊕ x_{j_r}` from Alice's `d`-bit message and compares
it to `ω_r`; otherwise Bob outputs the fair public coin `c.2`. -/
def betaPMBob {n m d : ℕ} (c : BetaPMCoin n d) (msg : BitString d)
    (y : BetaMatching n m × BitString m) : Bool :=
  let covered := Finset.univ.filter fun r : Fin m ↦ y.1.fst r ∈ c.1.1 ∧ y.1.snd r ∈ c.1.1
  if h : covered.Nonempty then
    let r := covered.min' h
    have hr : y.1.fst r ∈ c.1.1 ∧ y.1.snd r ∈ c.1.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    let p : Fin d := (c.1.1.orderIsoOfFin c.1.2).symm ⟨y.1.fst r, hr.1⟩
    let q : Fin d := (c.1.1.orderIsoOfFin c.1.2).symm ⟨y.1.snd r, hr.2⟩
    decide (y.2 r ≠ xor (msg p) (msg q))
  else
    c.2

/-- Explicit `d`-bit one-way public-coin protocol solving the `n`-dimensional `βPM` problem
(Main text Theorem 1, `main.tex:251-259`). -/
noncomputable def betaPMProtocol (n m d : ℕ) (hd : d ≤ n) :
    OneWayPublicCoinProtocol d (BetaPMCoin n d) (BitString n)
      (BetaMatching n m × BitString m) Bool where
  coinMeasure := (betaPMCoinPMF n d hd).toMeasure
  isProb := PMF.toMeasure.isProbabilityMeasure _
  alice := betaPMAlice
  bob := betaPMBob

/-- Realization of `betaPMProtocol` as a `Cslib.Communication.PublicCoin` protocol. -/
noncomputable def betaPMCslibPublicCoin (n m d : ℕ) (hd : d ≤ n) :
    PublicCoin (BitString n) (BetaMatching n m × BitString m) Bool :=
  (betaPMCoinPMF n d hd).map (betaPMProtocol n m d hd).toCslibProtocol

/-! ### Combinatorial and analytic bounds for Theorem 1 -/

private lemma betaPM_run_of_covered {n m d : ℕ} (hd : d ≤ n) (c : BetaPMCoin n d)
    (x : BitString n) (M : BetaMatching n m) (ω : BitString m)
    (hcov : ∃ r : Fin m, M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1) :
    BetaPMRelation x (M, ω) ((betaPMProtocol n m d hd).run c x (M, ω)) := by
  have hne : (Finset.univ.filter fun r : Fin m ↦ M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1).Nonempty := by
    obtain ⟨r, hr⟩ := hcov
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let r : Fin m := (Finset.univ.filter fun r : Fin m ↦ M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1).min' hne
  have hr : M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1 :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hrun : (betaPMProtocol n m d hd).run c x (M, ω) =
      decide (ω r ≠ M.parityString x r) := by
    change betaPMBob c (betaPMAlice c x) (M, ω) = decide (ω r ≠ M.parityString x r)
    unfold betaPMBob betaPMAlice
    dsimp only
    rw [dite_eq_left hne]
    have hp : c.1.1.orderEmbOfFin c.1.2 ((c.1.1.orderIsoOfFin c.1.2).symm ⟨M.fst r, hr.1⟩) =
        M.fst r := by
      simp [Finset.orderEmbOfFin]
    have hq : c.1.1.orderEmbOfFin c.1.2 ((c.1.1.orderIsoOfFin c.1.2).symm ⟨M.snd r, hr.2⟩) =
        M.snd r := by
      simp [Finset.orderEmbOfFin]
    change decide (ω r ≠ xor (x (c.1.1.orderEmbOfFin c.1.2
        ((c.1.1.orderIsoOfFin c.1.2).symm ⟨M.fst r, hr.1⟩)))
      (x (c.1.1.orderEmbOfFin c.1.2
        ((c.1.1.orderIsoOfFin c.1.2).symm ⟨M.snd r, hr.2⟩)))) =
      decide (ω r ≠ M.parityString x r)
    rw [hp, hq]
    rfl
  rw [hrun]
  constructor
  · intro hω
    dsimp only at hω
    rw [hω]
    simp only [ne_eq, not_true_eq_false, decide_false]
  · intro hω
    dsimp only at hω
    rw [hω]
    cases h : M.parityString x r <;> simp [h]

private lemma betaPM_run_of_not_covered {n m d : ℕ} (hd : d ≤ n) (c : BetaPMCoin n d)
    (x : BitString n) (M : BetaMatching n m) (ω : BitString m)
    (hncov : ∀ r : Fin m, ¬ (M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1)) :
    (betaPMProtocol n m d hd).run c x (M, ω) = c.2 := by
  have hempty :
      ¬ (Finset.univ.filter fun r : Fin m ↦ M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1).Nonempty := by
    rintro ⟨r, hr⟩
    exact hncov r (Finset.mem_filter.mp hr).2
  change betaPMBob c (betaPMAlice c x) (M, ω) = c.2
  unfold betaPMBob
  dsimp only
  rw [dite_eq_right hempty]

private lemma parityString_ne_not {n m : ℕ} (hm : 1 ≤ m) (M : BetaMatching n m)
    (x : BitString n) :
    M.parityString x ≠ fun r ↦ !(M.parityString x r) := by
  intro h
  have h0 := congrFun h ⟨0, hm⟩
  cases M.parityString x ⟨0, hm⟩ <;> simp at h0

/-- Set of `d`-element subsets of `Fin n` containing no complete edge of `M`. -/
private def noFullEdgeSet {n m : ℕ} (M : BetaMatching n m) (d : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard d (Finset.univ : Finset (Fin n))).filter
    fun S ↦ ∀ r : Fin m, ¬ (M.fst r ∈ S ∧ M.snd r ∈ S)

private lemma card_noFullEdgeSet_fiber {n m : ℕ} (M : BetaMatching n m) (d k : ℕ) (hk : k ≤ d) :
    ((noFullEdgeSet M d).filter fun S ↦ (S ∩ M.vertices).card = k).card =
      m.choose k * 2 ^ k * (n - 2 * m).choose (d - k) := by
  classical
  set target := (noFullEdgeSet M d).filter fun S ↦ (S ∩ M.vertices).card = k
  set domE : Finset (Finset (Fin m)) := Finset.powersetCard k (Finset.univ : Finset (Fin m))
  set domU : Finset (Finset (Fin n)) := Finset.powersetCard (d - k) M.verticesᶜ
  set dom := domE.sigma fun E ↦ E.powerset ×ˢ domU
  let φ : (Σ _E : Finset (Fin m), Finset (Fin m) × Finset (Fin n)) → Finset (Fin n) :=
    fun p ↦ (p.1.image fun r ↦ if r ∈ p.2.1 then M.snd r else M.fst r) ∪ p.2.2
  have hmem_image_vert : ∀ (E c : Finset (Fin m)) (v : Fin n),
      v ∈ (E.image fun r ↦ if r ∈ c then M.snd r else M.fst r) → v ∈ M.vertices := by
    intro E c v hv
    rw [Finset.mem_image] at hv
    obtain ⟨r, _, rfl⟩ := hv
    rw [BetaMatching.mem_vertices_iff]
    split_ifs
    · exact Or.inr ⟨r, rfl⟩
    · exact Or.inl ⟨r, rfl⟩
  have hpick_inj : ∀ (c : Finset (Fin m)),
      Function.Injective (fun r : Fin m ↦ if r ∈ c then M.snd r else M.fst r) := by
    intro c r s hrs
    dsimp only at hrs
    split_ifs at hrs with hr hs hs
    · exact M.snd_injective hrs
    · exact absurd hrs.symm (M.disjoint_endpoints s r)
    · exact absurd hrs (M.disjoint_endpoints r s)
    · exact M.fst_injective hrs
  have hφ_mem : ∀ p ∈ dom, φ p ∈ target := by
    intro p hp
    rcases p with ⟨E, c, U⟩
    simp only [dom, Finset.mem_sigma, Finset.mem_product, domE, domU,
      Finset.mem_powersetCard, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨_, hEcard⟩, hcE, hUsub, hUcard⟩
    set T := E.image fun r ↦ if r ∈ c then M.snd r else M.fst r
    have hTsub : T ⊆ M.vertices := fun v hv ↦ hmem_image_vert E c v hv
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective _ (hpick_inj c), hEcard]
    have hdisj : Disjoint T U :=
      Disjoint.mono hTsub hUsub disjoint_compl_right
    have hTU_inter : (T ∪ U) ∩ M.vertices = T := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTsub]
      have hUinter : U ∩ M.vertices = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hUsub disjoint_compl_left)
      rw [hUinter, Finset.union_empty]
    have hTU_card : (T ∪ U).card = d := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard, hUcard]
      omega
    have hnoedge : ∀ r : Fin m, ¬ (M.fst r ∈ T ∪ U ∧ M.snd r ∈ T ∪ U) := by
      intro r ⟨hfst, hsnd⟩
      have hfstT : M.fst r ∈ T := by
        have hfv : M.fst r ∈ M.vertices := (M.mem_vertices_iff _).mpr (Or.inl ⟨r, rfl⟩)
        rw [← hTU_inter]
        exact Finset.mem_inter.mpr ⟨hfst, hfv⟩
      have hsndT : M.snd r ∈ T := by
        have hsv : M.snd r ∈ M.vertices := (M.mem_vertices_iff _).mpr (Or.inr ⟨r, rfl⟩)
        rw [← hTU_inter]
        exact Finset.mem_inter.mpr ⟨hsnd, hsv⟩
      rw [Finset.mem_image] at hfstT hsndT
      obtain ⟨r₁, _, hr₁⟩ := hfstT
      obtain ⟨r₂, _, hr₂⟩ := hsndT
      by_cases hc₁ : r₁ ∈ c
      · rw [ite_eq_left hc₁] at hr₁
        exact M.disjoint_endpoints r r₁ hr₁.symm
      · rw [ite_eq_right hc₁] at hr₁
        have heq₁ : r₁ = r := M.fst_injective hr₁
        by_cases hc₂ : r₂ ∈ c
        · rw [ite_eq_left hc₂] at hr₂
          have heq₂ : r₂ = r := M.snd_injective hr₂
          subst heq₁ heq₂
          exact hc₁ hc₂
        · rw [ite_eq_right hc₂] at hr₂
          exact M.disjoint_endpoints r₂ r hr₂
    simp only [target, noFullEdgeSet, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨⟨hTU_card, hnoedge⟩, by rw [hTU_inter, hTcard]⟩
  have hφ_inj : ∀ p₁ ∈ dom, ∀ p₂ ∈ dom, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro ⟨E₁, c₁, U₁⟩ hp₁ ⟨E₂, c₂, U₂⟩ hp₂ hEq
    simp only [dom, Finset.mem_sigma, Finset.mem_product, domE, domU,
      Finset.mem_powersetCard, Finset.mem_powerset] at hp₁ hp₂
    rcases hp₁ with ⟨⟨_, _⟩, hc₁E₁, hU₁sub, _⟩
    rcases hp₂ with ⟨⟨_, _⟩, hc₂E₂, hU₂sub, _⟩
    set T₁ := E₁.image fun r ↦ if r ∈ c₁ then M.snd r else M.fst r
    set T₂ := E₂.image fun r ↦ if r ∈ c₂ then M.snd r else M.fst r
    have hT₁sub : T₁ ⊆ M.vertices := fun v hv ↦ hmem_image_vert E₁ c₁ v hv
    have hT₂sub : T₂ ⊆ M.vertices := fun v hv ↦ hmem_image_vert E₂ c₂ v hv
    have hT_eq : T₁ = T₂ := by
      have h1 : (T₁ ∪ U₁) ∩ M.vertices = T₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT₁sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hU₁sub disjoint_compl_left),
          Finset.union_empty]
      have h2 : (T₂ ∪ U₂) ∩ M.vertices = T₂ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT₂sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hU₂sub disjoint_compl_left),
          Finset.union_empty]
      have hEq' : T₁ ∪ U₁ = T₂ ∪ U₂ := hEq
      rw [← h1, ← h2, hEq']
    have hU_eq : U₁ = U₂ := by
      have h1 : (T₁ ∪ U₁) \ M.vertices = U₁ := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hT₁sub,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint
            (Disjoint.mono_left hU₁sub disjoint_compl_left)]
      have h2 : (T₂ ∪ U₂) \ M.vertices = U₂ := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hT₂sub,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint
            (Disjoint.mono_left hU₂sub disjoint_compl_left)]
      have hEq' : T₁ ∪ U₁ = T₂ ∪ U₂ := hEq
      rw [← h1, ← h2, hEq']
    have hE_eq : E₁ = E₂ := by
      ext r
      constructor
      · intro hr
        have hv : (if r ∈ c₁ then M.snd r else M.fst r) ∈ T₂ := by
          rw [← hT_eq]
          exact Finset.mem_image_of_mem _ hr
        rw [Finset.mem_image] at hv
        obtain ⟨s, hs, hsr⟩ := hv
        split_ifs at hsr with hc₂ hc₁ hc₁
        · exact M.snd_injective hsr ▸ hs
        · exact absurd hsr.symm (M.disjoint_endpoints r s)
        · exact absurd hsr (M.disjoint_endpoints s r)
        · exact M.fst_injective hsr ▸ hs
      · intro hr
        have hv : (if r ∈ c₂ then M.snd r else M.fst r) ∈ T₁ := by
          rw [hT_eq]
          exact Finset.mem_image_of_mem _ hr
        rw [Finset.mem_image] at hv
        obtain ⟨s, hs, hsr⟩ := hv
        split_ifs at hsr with hc₁ hc₂ hc₂
        · exact M.snd_injective hsr ▸ hs
        · exact absurd hsr.symm (M.disjoint_endpoints r s)
        · exact absurd hsr (M.disjoint_endpoints s r)
        · exact M.fst_injective hsr ▸ hs
    have hc_eq : c₁ = c₂ := by
      ext r
      constructor
      · intro hr
        have hrE : r ∈ E₁ := hc₁E₁ hr
        have hv : M.snd r ∈ T₂ := by
          rw [← hT_eq]
          have : (if r ∈ c₁ then M.snd r else M.fst r) ∈ T₁ := Finset.mem_image_of_mem _ hrE
          simpa [hr] using this
        rw [Finset.mem_image] at hv
        obtain ⟨s, _, hsr⟩ := hv
        by_cases hsc : s ∈ c₂
        · rw [ite_eq_left hsc] at hsr
          exact M.snd_injective hsr ▸ hsc
        · rw [ite_eq_right hsc] at hsr
          exact absurd hsr (M.disjoint_endpoints s r)
      · intro hr
        have hrE : r ∈ E₂ := hc₂E₂ hr
        have hv : M.snd r ∈ T₁ := by
          rw [hT_eq]
          have : (if r ∈ c₂ then M.snd r else M.fst r) ∈ T₂ := Finset.mem_image_of_mem _ hrE
          simpa [hr] using this
        rw [Finset.mem_image] at hv
        obtain ⟨s, _, hsr⟩ := hv
        by_cases hsc : s ∈ c₁
        · rw [ite_eq_left hsc] at hsr
          exact M.snd_injective hsr ▸ hsc
        · rw [ite_eq_right hsc] at hsr
          exact absurd hsr (M.disjoint_endpoints s r)
    subst hE_eq hc_eq hU_eq
    rfl
  have hφ_surj : ∀ S ∈ target, ∃ p, ∃ (_ : p ∈ dom), φ p = S := by
    intro S hS
    simp only [target, noFullEdgeSet, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS
    rcases hS with ⟨⟨hScard, hnoedge⟩, hInterCard⟩
    let E : Finset (Fin m) := Finset.univ.filter fun r ↦ M.fst r ∈ S ∨ M.snd r ∈ S
    let c : Finset (Fin m) := Finset.univ.filter fun r ↦ M.snd r ∈ S
    let U : Finset (Fin n) := S \ M.vertices
    have hcE : c ⊆ E := by
      intro r hr
      simp only [c, E, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact Or.inr hr
    have hImage : (E.image fun r ↦ if r ∈ c then M.snd r else M.fst r) = S ∩ M.vertices := by
      ext v
      simp only [Finset.mem_image, Finset.mem_inter, E, c, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨r, hrmem, rfl⟩
        split_ifs with hsnd
        · exact ⟨hsnd, (M.mem_vertices_iff _).mpr (Or.inr ⟨r, rfl⟩)⟩
        · have hfst : M.fst r ∈ S := hrmem.resolve_right hsnd
          exact ⟨hfst, (M.mem_vertices_iff _).mpr (Or.inl ⟨r, rfl⟩)⟩
      · rintro ⟨hvS, hvM⟩
        rw [M.mem_vertices_iff] at hvM
        rcases hvM with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · refine ⟨r, Or.inl hvS, ?_⟩
          have hsnd : M.snd r ∉ S := fun hs ↦ hnoedge r ⟨hvS, hs⟩
          simp [hsnd]
        · refine ⟨r, Or.inr hvS, ?_⟩
          simp [hvS]
    have hEcard : E.card = k := by
      have hcard := congrArg Finset.card hImage
      rw [Finset.card_image_of_injective _ (hpick_inj c), hInterCard] at hcard
      exact hcard
    have hUsub : U ⊆ M.verticesᶜ := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      exact Finset.mem_compl.mpr hv.2
    have hUcard : U.card = d - k := by
      have hsplit : U.card + (S ∩ M.vertices).card = S.card :=
        Finset.card_sdiff_add_card_inter S M.vertices
      rw [hScard, hInterCard] at hsplit
      omega
    refine ⟨⟨E, c, U⟩, ?_, ?_⟩
    · simp only [dom, Finset.mem_sigma, Finset.mem_product, domE, domU,
        Finset.mem_powersetCard, Finset.mem_powerset]
      exact ⟨⟨Finset.subset_univ _, hEcard⟩, hcE, hUsub, hUcard⟩
    · change (E.image fun r ↦ if r ∈ c then M.snd r else M.fst r) ∪ U = S
      rw [hImage, Finset.union_comm]
      exact Finset.sdiff_union_inter S M.vertices
  have hcard_eq : target.card = dom.card :=
    (Finset.card_bij (fun p _ ↦ φ p) hφ_mem hφ_inj hφ_surj).symm
  rw [hcard_eq]
  simp only [dom, Finset.card_sigma, Finset.card_product, Finset.card_powerset, domE, domU,
    Finset.card_powersetCard, Fintype.card_fin, Finset.card_compl, M.card_vertices]
  calc
    ∑ E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        2 ^ E.card * (n - 2 * m).choose (d - k)
      = ∑ _E ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          2 ^ k * (n - 2 * m).choose (d - k) := by
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        rw [(Finset.mem_powersetCard.mp hE).2]
    _ = m.choose k * (2 ^ k * (n - 2 * m).choose (d - k)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ = m.choose k * 2 ^ k * (n - 2 * m).choose (d - k) := by ring

private lemma card_noFullEdgeSet {n m : ℕ} (M : BetaMatching n m) (d : ℕ) :
    (noFullEdgeSet M d).card =
      ∑ k ∈ Finset.range (d + 1), m.choose k * 2 ^ k * (n - 2 * m).choose (d - k) := by
  have hmaps : ∀ S ∈ noFullEdgeSet M d, (S ∩ M.vertices).card ∈ Finset.range (d + 1) := by
    intro S hS
    simp only [noFullEdgeSet, Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hle : (S ∩ M.vertices).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact card_noFullEdgeSet_fiber M d k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma choose_mul_two_pow_le_exp {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m.choose k : ℝ) * (2 : ℝ) ^ k ≤
      ((2 * m).choose k : ℝ) * Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ))) := by
  by_cases hkm : k ≤ m
  · induction k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, zero_mul,
        neg_zero, zero_div, Real.exp_zero, le_refl]
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hkm
      have ih' := ih hk_le
      have hstep1 : ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) := by
        have hnat := Nat.choose_succ_right_eq m k
        have hcast : ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
            (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep2 : ((k + 1 : ℕ) : ℝ) * ((2 * m).choose (k + 1) : ℝ) =
          ((2 * m - k : ℕ) : ℝ) * ((2 * m).choose k : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (2 * m) k
        have hcast : (((2 * m).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
            ((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h2mk_pos : (0 : ℝ) < (2 * m - k : ℕ) := by
        have : k < 2 * m := by omega
        exact_mod_cast Nat.sub_pos_of_lt this
      have hm_pos : (0 : ℝ) < m := by positivity
      have hratio : (2 * ((m - k : ℕ) : ℝ)) / ((2 * m - k : ℕ) : ℝ) ≤
          Real.exp (-(k : ℝ) / (2 * (m : ℝ))) := by
        have hsub1 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
        have hsub2 : ((2 * m - k : ℕ) : ℝ) = 2 * (m : ℝ) - (k : ℝ) := by
          have : k ≤ 2 * m := by omega
          rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat]
        have h2mk_le : 2 * (m : ℝ) - (k : ℝ) ≤ 2 * (m : ℝ) := by linarith
        have hfrac : (k : ℝ) / (2 * (m : ℝ)) ≤ (k : ℝ) / (2 * (m : ℝ) - (k : ℝ)) := by
          gcongr
          rw [← hsub2]
          exact h2mk_pos
        have halg : (2 * ((m : ℝ) - (k : ℝ))) / (2 * (m : ℝ) - (k : ℝ)) =
            1 - (k : ℝ) / (2 * (m : ℝ) - (k : ℝ)) := by
          have hne : 2 * (m : ℝ) - (k : ℝ) ≠ 0 := by rw [← hsub2]; exact h2mk_pos.ne'
          field_simp
          ring
        rw [hsub1, hsub2, halg]
        calc
          1 - (k : ℝ) / (2 * (m : ℝ) - (k : ℝ))
            ≤ 1 - (k : ℝ) / (2 * (m : ℝ)) := by linarith
          _ = -(k : ℝ) / (2 * (m : ℝ)) + 1 := by ring
          _ ≤ Real.exp (-(k : ℝ) / (2 * (m : ℝ))) := Real.add_one_le_exp _
      have hexp_eq :
          Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ))) *
              Real.exp (-(k : ℝ) / (2 * (m : ℝ))) =
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / (4 * (m : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
        ring
      have hchoose_succ :
          (m.choose (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) =
            (2 * ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((m.choose k : ℝ) * (2 : ℝ) ^ k) := by
        rw [pow_succ]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
        have h1 : (m.choose (k + 1) : ℝ) =
            ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hne, mul_comm, hstep1]
        rw [h1]
        ring
      have h2m_succ :
          ((2 * m).choose (k + 1) : ℝ) =
            (((2 * m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((2 * m).choose k : ℝ) := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
        rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, hstep2]
      rw [hchoose_succ, h2m_succ]
      have hfac_nonneg : 0 ≤ 2 * ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      calc
        (2 * ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((m.choose k : ℝ) * (2 : ℝ) ^ k)
          ≤ (2 * ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
              (((2 * m).choose k : ℝ) * Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left ih' hfac_nonneg
        _ = ((((2 * m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((2 * m).choose k : ℝ)) *
              (((2 * ((m - k : ℕ) : ℝ)) / ((2 * m - k : ℕ) : ℝ)) *
                Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))) := by
            have hne : ((2 * m - k : ℕ) : ℝ) ≠ 0 := h2mk_pos.ne'
            field_simp
        _ ≤ ((((2 * m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((2 * m).choose k : ℝ)) *
              (Real.exp (-(k : ℝ) / (2 * (m : ℝ))) *
                Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))) := by
            gcongr
        _ = ((((2 * m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((2 * m).choose k : ℝ)) *
              Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / (4 * (m : ℝ))) := by
            rw [mul_comm (Real.exp (-(k : ℝ) / (2 * (m : ℝ)))), hexp_eq]
  · have hlt : m < k := Nat.lt_of_not_ge hkm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    positivity

/-- **Main text Theorem 1 (`theo:betapm_communication`, `main.tex:251-259`)**:
For any `n`, `m = β n ≥ 1` with `2m ≤ n`, and communication budget `d ≤ n`, the explicit `d`-bit
one-way public-coin protocol `betaPMProtocol n m d hd` solves the `n`-dimensional `βPM` problem
on every valid input `(x, (M, ω))` with error probability at most `epsBetaPM n m d`. -/
theorem betaPM_classical_protocol_error_le {n m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ n)
    (x : BitString n) (M : BetaMatching n m) (ω : BitString m)
    (hvalid : BetaPMValid x (M, ω)) :
    (betaPMProtocol n m d hd).errorProb BetaPMRelation x (M, ω) ≤ epsBetaPM n m d := by
  classical
  have hne_coin : Nonempty (BetaPMCoin n d) := nonempty_betaPMCoin hd
  let errSet : Set (BetaPMCoin n d) :=
    {c | ¬ BetaPMRelation x (M, ω) ((betaPMProtocol n m d hd).run c x (M, ω))}
  have herr_eq : (betaPMProtocol n m d hd).errorProb BetaPMRelation x (M, ω) =
      ((betaPMCoinPMF n d hd).toMeasure.real errSet) := rfl
  rw [herr_eq]
  -- Compute exact cardinality of `BetaPMCoin n d`
  have hcard_coin : Fintype.card (BetaPMCoin n d) = 2 * n.choose d := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have hsub : Fintype.card {S : Finset (Fin n) // S.card = d} = n.choose d := by
      have heq : {S : Finset (Fin n) // S.card = d} ≃
          {S : Finset (Fin n) // S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} :=
        Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    rw [hsub, mul_comm]
  -- Characterize the failure set as `(S ∈ noFullEdgeSet M d) ∧ (b = !ans)`
  let ans : Bool := decide (ω ≠ M.parityString x)
  have hans_rel : ∀ b : Bool, BetaPMRelation x (M, ω) b ↔ b = ans :=
    betaPMRelation_iff_of_valid hm hvalid
  let errFinset : Finset (BetaPMCoin n d) :=
    Finset.univ.filter fun c ↦ c.1.1 ∈ noFullEdgeSet M d ∧ c.2 = !ans
  have herr_sub : errSet ⊆ (errFinset : Set (BetaPMCoin n d)) := by
    intro c hc
    simp only [errSet, Set.mem_ofPred_eq] at hc
    have hncov : ∀ r : Fin m, ¬ (M.fst r ∈ c.1.1 ∧ M.snd r ∈ c.1.1) := by
      by_contra hcov
      push Not at hcov
      exact hc (betaPM_run_of_covered hd c x M ω hcov)
    have hrun := betaPM_run_of_not_covered hd c x M ω hncov
    have hbne : c.2 ≠ ans := by
      intro hEq
      apply hc
      rw [hrun, hans_rel]
      exact hEq
    have hbeq : c.2 = !ans := by
      cases c2 : c.2 <;> cases a : ans <;> simp_all
    simp only [Finset.mem_coe, errFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      noFullEdgeSet, Finset.mem_powersetCard, Finset.subset_univ, c.1.2]
    exact ⟨hncov, hbeq⟩
  have herr_card : errFinset.card = (noFullEdgeSet M d).card := by
    let c0 : BetaPMCoin n d := Classical.choice hne_coin
    let g : Finset (Fin n) → BetaPMCoin n d := fun S ↦
      if h : S.card = d then (⟨S, h⟩, !ans) else (c0.1, !ans)
    refine (Finset.card_bij (fun S _ ↦ g S) ?_ ?_ ?_).symm
    · intro S hS
      have hScard : S.card = d := by
        simp only [noFullEdgeSet, Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact hS.1.2
      simp only [g, dite_eq_left hScard, errFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hS, trivial⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : S₁.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
      have h2 : S₂.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
      simp only [g, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq, Subtype.mk.injEq] at hEq
      exact hEq.1
    · intro c hc
      simp only [errFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨c.1.1, hc.1, ?_⟩
      simp only [g, dite_eq_left c.1.2]
      ext
      · rfl
      · exact hc.2.symm
  -- Evaluate uniform measure of `errFinset`
  have hmeas_le :
      (betaPMCoinPMF n d hd).toMeasure.real errSet ≤
        ((noFullEdgeSet M d).card : ℝ) / (2 * (n.choose d : ℝ)) := by
    have h1 : (betaPMCoinPMF n d hd).toMeasure.real errSet ≤
        (betaPMCoinPMF n d hd).toMeasure.real (errFinset : Set (BetaPMCoin n d)) :=
      measureReal_mono herr_sub
    have h2 : (betaPMCoinPMF n d hd).toMeasure.real (errFinset : Set (BetaPMCoin n d)) =
        (errFinset.card : ℝ) / (2 * (n.choose d : ℝ)) := by
      rw [Measure.real, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ a)]
      have hval : ∀ a : BetaPMCoin n d,
          ((betaPMCoinPMF n d hd) a).toReal = (1 : ℝ) / (2 * (n.choose d : ℝ)) := by
        intro a
        rw [betaPMCoinPMF, PMF.uniformOfFintype_apply, hcard_coin, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat, one_div]
      simp_rw [hval]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [← herr_card, ← h2]
    exact h1
  -- Apply combinatorial identity and exponential bound
  refine hmeas_le.trans ?_
  rw [card_noFullEdgeSet, Nat.cast_sum, Finset.sum_div]
  refine sum_le_epsBetaPM fun k _ ↦ ?_
  push_cast
  have hexp := choose_mul_two_pow_le_exp hm k
  have hden_nonneg : 0 ≤ (2 * (n.choose d : ℝ)) := by positivity
  have hrem_nonneg : 0 ≤ ((n - 2 * m).choose (d - k) : ℝ) := by positivity
  calc
    (m.choose k : ℝ) * 2 ^ k * ((n - 2 * m).choose (d - k) : ℝ) / (2 * (n.choose d : ℝ))
      ≤ (((2 * m).choose k : ℝ) * Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))) *
          ((n - 2 * m).choose (d - k) : ℝ) / (2 * (n.choose d : ℝ)) := by gcongr
    _ = ((2 * m).choose k : ℝ) * ((n - 2 * m).choose (d - k) : ℝ) / (2 * (n.choose d : ℝ)) *
          Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ))) := by ring

/-- The `Cslib.Communication.PublicCoin` realization `betaPMCslibPublicCoin` has tree depth at
most `d + 1` and achieves worst-case error probability at most `epsBetaPM n m d` on all valid
`βPM` inputs. -/
theorem betaPM_cslib_publicCoin_solves {n m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ n) :
    (betaPMCslibPublicCoin n m d hd).depth ≤ d + 1 ∧
      ∀ (x : BitString n) (M : BetaMatching n m) (ω : BitString m),
        BetaPMValid x (M, ω) →
        (betaPMCslibPublicCoin n m d hd).errorProb BetaPMRelation x (M, ω) ≤
          epsBetaPM n m d := by
  constructor
  · rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [betaPMCslibPublicCoin, PMF.mem_support_map_iff] at hp
    obtain ⟨c, _, rfl⟩ := hp
    exact Nat.cast_le.mpr ((betaPMProtocol n m d hd).depth_toCslibProtocol_le c)
  · intro x M ω hvalid
    have hprob : (betaPMCslibPublicCoin n m d hd).errorProb BetaPMRelation x (M, ω) =
        (betaPMProtocol n m d hd).errorProb BetaPMRelation x (M, ω) := by
      rw [OneWayPublicCoinProtocol.errorProb_eq_toReal]
      simp only [PublicCoin.errorProb, betaPMCslibPublicCoin, PMF.errorProb, betaPMProtocol]
      have hout : ((betaPMCoinPMF n d hd).map
          (betaPMProtocol n m d hd).toCslibProtocol).toOuterMeasure
          {p | ¬ BetaPMRelation x (M, ω) (p.run x (M, ω))} =
          (betaPMCoinPMF n d hd).toMeasure
            {c | ¬ BetaPMRelation x (M, ω) ((betaPMProtocol n m d hd).run c x (M, ω))} := by
        rw [PMF.toOuterMeasure_map_apply,
          PMF.toMeasure_apply_eq_toOuterMeasure_apply (betaPMCoinPMF n d hd) _]
        · congr 1
          ext c
          simp only [Set.mem_preimage, Set.mem_ofPred_eq,
            OneWayPublicCoinProtocol.run_toCslibProtocol]
        · exact (Set.toFinite _).measurableSet
      exact congrArg ENNReal.toReal hout
    rw [hprob]
    exact betaPM_classical_protocol_error_le hm hd x M ω hvalid

/-! ### Supplementary §2: Exact action of Bob's quantum decoding operator `L_{βPM}(M, ω)` -/

/-- Action of `P^(M)` on Alice's coherent-state amplitude vector (`main.tex:840-844`):
for each edge `k`, mode `2k` receives `(α/√n)(-1)^{x_{i_k}}` and mode `2k+1` receives
`(α/√n)(-1)^{x_{j_k}}`. -/
theorem permMatchingMatrix_mulVec {n m : ℕ} (M : BetaMatching n m) (α : ℂ) (x : BitString n)
    (r : Fin (2 * m)) :
    (permMatchingMatrix M).mulVec (aliceAmplitudeVec α x) r =
      if (r : ℕ) % 2 = 0 then
        aliceAmplitudeVec α x (M.fst ⟨(r : ℕ) / 2, by omega⟩)
      else
        aliceAmplitudeVec α x (M.snd ⟨(r : ℕ) / 2, by omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, permMatchingMatrix_apply]
  split_ifs with hr
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action of `H P^(M)` on Alice's amplitude vector (`main.tex:853-868`):
pairwise interference encodes the sum and difference of `(-1)^{x_{i_k}}` and `(-1)^{x_{j_k}}`. -/
theorem hadamard_permMatching_mulVec {n m : ℕ} (M : BetaMatching n m) (α : ℂ) (x : BitString n)
    (k : Fin m) :
    ((hadamardBlockMatrix m * permMatchingMatrix M).mulVec (aliceAmplitudeVec α x)
        ⟨2 * (k : ℕ), by omega⟩ =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (aliceAmplitudeVec α x (M.fst k) + aliceAmplitudeVec α x (M.snd k))) ∧
    ((hadamardBlockMatrix m * permMatchingMatrix M).mulVec (aliceAmplitudeVec α x)
        ⟨2 * (k : ℕ) + 1, by omega⟩ =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (aliceAmplitudeVec α x (M.fst k) - aliceAmplitudeVec α x (M.snd k))) := by
  let v := (permMatchingMatrix M).mulVec (aliceAmplitudeVec α x)
  have hmul : (hadamardBlockMatrix m * permMatchingMatrix M).mulVec (aliceAmplitudeVec α x) =
      (hadamardBlockMatrix m).mulVec v := by
    rw [← Matrix.mulVec_mulVec]
  let c0 : Fin (2 * m) := ⟨2 * (k : ℕ), by omega⟩
  let c1 : Fin (2 * m) := ⟨2 * (k : ℕ) + 1, by omega⟩
  have hne : c0 ≠ c1 := by
    intro h
    have := congrArg Fin.val h
    simp only [c0, c1] at this
    omega
  have hzero : ∀ (r : Fin (2 * m)), (r : ℕ) / 2 = (k : ℕ) →
      ∀ c ∉ ({c0, c1} : Finset (Fin (2 * m))),
        hadamardBlockMatrix m r c * v c = 0 := by
    intro r hr c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hdiv : (r : ℕ) / 2 ≠ (c : ℕ) / 2 := by
      intro hdiv
      rw [hr] at hdiv
      have hcval : (c : ℕ) = 2 * (k : ℕ) ∨ (c : ℕ) = 2 * (k : ℕ) + 1 := by omega
      rcases hcval with h | h
      · exact hc.1 (Fin.ext h)
      · exact hc.2 (Fin.ext h)
    simp only [hadamardBlockMatrix_apply, ite_eq_right hdiv, zero_mul]
  have hv0 : v c0 = aliceAmplitudeVec α x (M.fst k) := by
    dsimp only [v]
    rw [permMatchingMatrix_mulVec]
    have hm0 : (c0 : ℕ) % 2 = 0 := by simp [c0]
    have hd0 : (⟨(c0 : ℕ) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp [c0])
    simp only [hm0, ↓reduceIte, hd0]
  have hv1 : v c1 = aliceAmplitudeVec α x (M.snd k) := by
    dsimp only [v]
    rw [permMatchingMatrix_mulVec]
    have hm1 : (c1 : ℕ) % 2 ≠ 0 := by simp [c1]
    have hd1 : (⟨(c1 : ℕ) / 2, by omega⟩ : Fin m) = k := Fin.ext (by simp [c1]; omega)
    simp only [hm1, ↓reduceIte, hd1]
  rw [hmul]
  constructor
  · change ∑ c : Fin (2 * m), hadamardBlockMatrix m c0 c * v c = _
    rw [← Finset.sum_subset (Finset.subset_univ ({c0, c1} : Finset (Fin (2 * m))))
      (fun c _ hc ↦ hzero c0 (by simp [c0]) c hc), Finset.sum_pair hne, hv0, hv1]
    have h00 : hadamardBlockMatrix m c0 c0 = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [hadamardBlockMatrix_apply, c0]
    have h01 : hadamardBlockMatrix m c0 c1 = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [hadamardBlockMatrix_apply, c0, c1, show (2 * (k : ℕ) + 1) / 2 = (k : ℕ) by omega]
    rw [h00, h01]
    ring
  · change ∑ c : Fin (2 * m), hadamardBlockMatrix m c1 c * v c = _
    rw [← Finset.sum_subset (Finset.subset_univ ({c0, c1} : Finset (Fin (2 * m))))
      (fun c _ hc ↦ hzero c1 (by simp [c1]; omega) c hc), Finset.sum_pair hne, hv0, hv1]
    have h10 : hadamardBlockMatrix m c1 c0 = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [hadamardBlockMatrix_apply, c0, c1, show (2 * (k : ℕ) + 1) / 2 = (k : ℕ) by omega]
    have h11 : hadamardBlockMatrix m c1 c1 = -((Real.sqrt 2 : ℂ)⁻¹) := by
      simp [hadamardBlockMatrix_apply, c1]
    rw [h10, h11]
    ring

private lemma swapOmegaMatrix_mulVec_apply {m : ℕ} (ω : BitString m) (v : Fin (2 * m) → ℂ)
    (k : Fin m) (b : Fin 2) :
    (swapOmegaMatrix ω).mulVec v ⟨2 * (k : ℕ) + (b : ℕ), by omega⟩ =
      if ω k then
        v ⟨2 * (k : ℕ) + (1 - (b : ℕ)), by omega⟩
      else
        v ⟨2 * (k : ℕ) + (b : ℕ), by omega⟩ := by
  let r : Fin (2 * m) := ⟨2 * (k : ℕ) + (b : ℕ), by omega⟩
  let tgt : Fin (2 * m) :=
    if ω k then ⟨2 * (k : ℕ) + (1 - (b : ℕ)), by omega⟩ else r
  have hrhs : (if ω k then v ⟨2 * (k : ℕ) + (1 - (b : ℕ)), by omega⟩ else v r) = v tgt := by
    dsimp only [tgt]
    split_ifs <;> rfl
  rw [hrhs]
  change ∑ j : Fin (2 * m), swapOmegaMatrix ω r j * v j = v tgt
  have hr_div : (r : ℕ) / 2 = (k : ℕ) := by dsimp only [r]; omega
  have hr_mod : (r : ℕ) % 2 = (b : ℕ) := by dsimp only [r]; omega
  have hfin_k : (⟨(r : ℕ) / 2, by omega⟩ : Fin m) = k := Fin.ext hr_div
  rw [Finset.sum_eq_single tgt]
  · simp only [swapOmegaMatrix_apply]
    have htgt_div : (r : ℕ) / 2 = (tgt : ℕ) / 2 := by
      dsimp only [tgt, r]
      split_ifs
      · simp; omega
      · rfl
    rw [ite_eq_left htgt_div, hfin_k]
    cases hω : ω k
    · simp only [Bool.false_eq_true, ↓reduceIte, tgt, hω, one_mul]
    · have hmod_ne : (r : ℕ) % 2 ≠ (tgt : ℕ) % 2 := by
        simp only [tgt, hω, ↓reduceIte, hr_mod]
        omega
      simp only [↓reduceIte, ite_eq_left hmod_ne, one_mul]
  · intro j _ hne
    simp only [swapOmegaMatrix_apply]
    by_cases hdiv : (r : ℕ) / 2 = (j : ℕ) / 2
    · rw [ite_eq_left hdiv, hfin_k]
      cases hω : ω k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod_ne : (r : ℕ) % 2 ≠ (j : ℕ) % 2 := by
          intro hmod
          apply hne
          apply Fin.ext
          simp only [tgt, hω, Bool.false_eq_true, ↓reduceIte]
          omega
        simp only [ite_eq_right hmod_ne, zero_mul]
      · simp only [↓reduceIte]
        have hmod_eq : ¬ ((r : ℕ) % 2 ≠ (j : ℕ) % 2) := by
          intro hmod
          apply hne
          apply Fin.ext
          simp only [tgt, hω, ↓reduceIte]
          omega
        simp only [ite_eq_right hmod_eq, zero_mul]
    · rw [ite_eq_right hdiv, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ tgt) h

private lemma permOmegaMatrix_mulVec_H {m : ℕ} (ω : BitString m) (v : Fin (2 * m) → ℂ)
    (k : Fin m) :
    (permOmegaMatrix ω).mulVec v ⟨(k : ℕ), by omega⟩ =
      if ω k then v ⟨2 * (k : ℕ) + 1, by omega⟩ else v ⟨2 * (k : ℕ), by omega⟩ := by
  rw [permOmegaMatrix_mulVec]
  let idx0 : Fin (2 * m) := ⟨2 * (k : ℕ), by omega⟩
  change ∑ c : Fin (2 * m), reorgMatrix m ⟨(k : ℕ), by omega⟩ c *
      (swapOmegaMatrix ω).mulVec v c = _
  rw [Finset.sum_eq_single idx0]
  · simp only [reorgMatrix_apply, k.isLt, ↓reduceIte, idx0, one_mul]
    simpa [idx0] using swapOmegaMatrix_mulVec_apply ω v k 0
  · intro c _ hne
    have hc : (c : ℕ) ≠ 2 * (k : ℕ) := fun h ↦ hne (Fin.ext h)
    simp only [reorgMatrix_apply, k.isLt, ↓reduceIte, hc, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ idx0) h

private lemma permOmegaMatrix_mulVec_V {m : ℕ} (ω : BitString m) (v : Fin (2 * m) → ℂ)
    (k : Fin m) :
    (permOmegaMatrix ω).mulVec v ⟨m + (k : ℕ), by omega⟩ =
      if ω k then v ⟨2 * (k : ℕ), by omega⟩ else v ⟨2 * (k : ℕ) + 1, by omega⟩ := by
  rw [permOmegaMatrix_mulVec]
  let idx1 : Fin (2 * m) := ⟨2 * (k : ℕ) + 1, by omega⟩
  have hge : ¬ (m + (k : ℕ) < m) := by omega
  have hsub : m + (k : ℕ) - m = (k : ℕ) := by omega
  change ∑ c : Fin (2 * m), reorgMatrix m ⟨m + (k : ℕ), by omega⟩ c *
      (swapOmegaMatrix ω).mulVec v c = _
  rw [Finset.sum_eq_single idx1]
  · simp only [reorgMatrix_apply, hge, ↓reduceIte, hsub, idx1, one_mul]
    simpa [idx1] using swapOmegaMatrix_mulVec_apply ω v k 1
  · intro c _ hne
    have hc : (c : ℕ) ≠ 2 * (k : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
    simp only [reorgMatrix_apply, hge, ↓reduceIte, hsub, hc, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ idx1) h

private lemma norm_sq_mode_amp {n : ℕ} (α : ℂ) (a b : Bool) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ *
      (α / (Real.sqrt n : ℂ) * (if a then (-1 : ℂ) else 1) +
        α / (Real.sqrt n : ℂ) * (if b then (-1 : ℂ) else 1))‖ ^ 2 =
      (if xor a b = false then 2 * ‖α‖ ^ 2 / (n : ℝ) else 0) ∧
    ‖(Real.sqrt 2 : ℂ)⁻¹ *
      (α / (Real.sqrt n : ℂ) * (if a then (-1 : ℂ) else 1) -
        α / (Real.sqrt n : ℂ) * (if b then (-1 : ℂ) else 1))‖ ^ 2 =
      (if xor a b = true then 2 * ‖α‖ ^ 2 / (n : ℝ) else 0) := by
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn' : (Real.sqrt n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hfactor : ∀ s : ℂ, ‖s‖ = 1 →
      ‖(Real.sqrt 2 : ℂ)⁻¹ * (s * (α / (Real.sqrt n : ℂ)) + s * (α / (Real.sqrt n : ℂ)))‖ ^ 2 =
        2 * ‖α‖ ^ 2 / (n : ℝ) := by
    intro s hs
    have hring : (Real.sqrt 2 : ℂ)⁻¹ *
        (s * (α / (Real.sqrt n : ℂ)) + s * (α / (Real.sqrt n : ℂ))) =
        s * (2 * (Real.sqrt 2 : ℂ)⁻¹ * α / (Real.sqrt n : ℂ)) := by ring
    rw [hring, norm_mul, hs, one_mul, norm_div, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_pow, mul_pow, mul_pow, inv_pow, h2, hn']
    ring
  have hpos : ‖(Real.sqrt 2 : ℂ)⁻¹ * (α / (Real.sqrt n : ℂ) + α / (Real.sqrt n : ℂ))‖ ^ 2 =
      2 * ‖α‖ ^ 2 / (n : ℝ) := by
    simpa [one_mul] using hfactor 1 norm_one
  have hneg : ‖(Real.sqrt 2 : ℂ)⁻¹ * (-(α / (Real.sqrt n : ℂ)) + -(α / (Real.sqrt n : ℂ)))‖ ^ 2 =
      2 * ‖α‖ ^ 2 / (n : ℝ) := by
    simpa [neg_one_mul] using hfactor (-1) (by simp)
  cases a <;> cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
      mul_one, mul_neg, sub_self, add_neg_cancel, neg_add_cancel, mul_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), sub_neg_eq_add, Bool.not_false, Bool.not_true]
  · exact ⟨hpos, trivial⟩
  · exact ⟨by simp, hpos⟩
  · exact ⟨by simp, by simpa [sub_eq_add_neg] using hneg⟩
  · exact ⟨hneg, trivial⟩

/-- Output squared intensity in the `H` detection region (`k < m`) after applying
`L_{βPM}(M, ω)` to Alice's coherent-state amplitude vector (Supplementary Material §2,
`main.tex:895`). -/
theorem betaPMOperator_mulVec_H_norm_sq {n m : ℕ} (M : BetaMatching n m)
    (ω : BitString m) (α : ℂ) (x : BitString n) (k : Fin m) :
    ‖(betaPMOperator M ω).mulVec (aliceAmplitudeVec α x) ⟨(k : ℕ), by omega⟩‖ ^ 2 =
      if ω k = M.parityString x k then 2 * ‖α‖ ^ 2 / (n : ℝ) else 0 := by
  rw [betaPMOperator_mulVec, permOmegaMatrix_mulVec_H]
  have hhp := hadamard_permMatching_mulVec M α x k
  have hnorm := norm_sq_mode_amp (n := n) α (x (M.fst k)) (x (M.snd k))
  cases hω : ω k
  · simp only [Bool.false_eq_true, ↓reduceIte, hhp.1, aliceAmplitudeVec_apply,
      BetaMatching.parityString_apply]
    simpa only [eq_comm (a := false)] using hnorm.1
  · simp only [↓reduceIte, hhp.2, aliceAmplitudeVec_apply, BetaMatching.parityString_apply]
    simpa only [eq_comm (a := true)] using hnorm.2

/-- Output squared intensity in the `V` detection region (`m ≤ k < 2m`) after applying
`L_{βPM}(M, ω)` to Alice's coherent-state amplitude vector (Supplementary Material §2,
`main.tex:895`). -/
theorem betaPMOperator_mulVec_V_norm_sq {n m : ℕ} (M : BetaMatching n m)
    (ω : BitString m) (α : ℂ) (x : BitString n) (k : Fin m) :
    ‖(betaPMOperator M ω).mulVec (aliceAmplitudeVec α x) ⟨m + (k : ℕ), by omega⟩‖ ^ 2 =
      if ω k = M.parityString x k then 0 else 2 * ‖α‖ ^ 2 / (n : ℝ) := by
  rw [betaPMOperator_mulVec, permOmegaMatrix_mulVec_V]
  have hhp := hadamard_permMatching_mulVec M α x k
  have hnorm := norm_sq_mode_amp (n := n) α (x (M.fst k)) (x (M.snd k))
  cases hω : ω k
  · simp only [Bool.false_eq_true, ↓reduceIte, hhp.2, aliceAmplitudeVec_apply,
      BetaMatching.parityString_apply]
    rw [hnorm.2]
    by_cases hp : (x (M.fst k) ^^ x (M.snd k)) = true
    · simp [hp]
    · simp [hp]
  · simp only [↓reduceIte, hhp.1, aliceAmplitudeVec_apply, BetaMatching.parityString_apply]
    rw [hnorm.1]
    by_cases hp : (x (M.fst k) ^^ x (M.snd k)) = false
    · simp [hp]
    · simp [hp]

/-- Exact total `H`- and `V`-region output intensities when `ω = z(x, M)` (answer `0`):
all `2m |α|² / n = 2β |α|²` intensity concentrates in the `H` region and `0` in `V`
(Supplementary Material §2, `main.tex:895`). -/
theorem betaPMOperator_intensities_of_eq {n m : ℕ} (M : BetaMatching n m)
    (α : ℂ) (x : BitString n) :
    (∑ k : Fin m,
        ‖(betaPMOperator M (M.parityString x)).mulVec (aliceAmplitudeVec α x)
          ⟨(k : ℕ), by omega⟩‖ ^ 2 =
      2 * (m : ℝ) * ‖α‖ ^ 2 / (n : ℝ)) ∧
    (∑ k : Fin m,
        ‖(betaPMOperator M (M.parityString x)).mulVec (aliceAmplitudeVec α x)
          ⟨m + (k : ℕ), by omega⟩‖ ^ 2 = 0) := by
  constructor
  · simp only [betaPMOperator_mulVec_H_norm_sq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [betaPMOperator_mulVec_V_norm_sq, ↓reduceIte, Finset.sum_const_zero]

/-- Exact total `H`- and `V`-region output intensities when `ω = ¬z(x, M)` (answer `1`):
all `2m |α|² / n = 2β |α|²` intensity concentrates in the `V` region and `0` in `H`
(Supplementary Material §2, `main.tex:895`). -/
theorem betaPMOperator_intensities_of_neg {n m : ℕ} (M : BetaMatching n m)
    (α : ℂ) (x : BitString n) :
    (∑ k : Fin m,
        ‖(betaPMOperator M (fun r ↦ !(M.parityString x r))).mulVec (aliceAmplitudeVec α x)
          ⟨(k : ℕ), by omega⟩‖ ^ 2 = 0) ∧
    (∑ k : Fin m,
        ‖(betaPMOperator M (fun r ↦ !(M.parityString x r))).mulVec (aliceAmplitudeVec α x)
          ⟨m + (k : ℕ), by omega⟩‖ ^ 2 =
      2 * (m : ℝ) * ‖α‖ ^ 2 / (n : ℝ)) := by
  have hne : ∀ k : Fin m, ((!(M.parityString x k)) = M.parityString x k) ↔ False := by
    intro k
    cases M.parityString x k <;> simp
  constructor
  · simp only [betaPMOperator_mulVec_H_norm_sq, hne, ↓reduceIte, Finset.sum_const_zero]
  · simp only [betaPMOperator_mulVec_V_norm_sq, hne, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ### Non-degenerate joint-hypothesis witness for Theorem 1 -/

/-- Unconditional non-degenerate witness showing that all hypotheses of
`betaPM_classical_protocol_error_le` are jointly inhabited on a genuine `4`-mode, `2`-edge
(`β = 1/2`) partial matching with `d = 2` bits of communication. -/
theorem betaPM_nonvacuity_witness :
    ∃ (x : BitString 4) (M : BetaMatching 4 2) (ω : BitString 2),
      BetaPMValid x (M, ω) ∧
        (betaPMProtocol 4 2 2 (by decide)).errorProb BetaPMRelation x (M, ω) ≤
          epsBetaPM 4 2 2 := by
  let M : BetaMatching 4 2 :=
    { fst := fun r ↦ ⟨2 * (r : ℕ), by omega⟩
      snd := fun r ↦ ⟨2 * (r : ℕ) + 1, by omega⟩
      fst_injective := fun r s h ↦ by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega)
      snd_injective := fun r s h ↦ by
        have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega)
      disjoint_endpoints := fun r s h ↦ by
        have := congrArg Fin.val h
        simp only at this
        omega }
  let x : BitString 4 := ![true, false, true, true]
  let ω : BitString 2 := M.parityString x
  refine ⟨x, M, ω, Or.inl rfl, ?_⟩
  exact betaPM_classical_protocol_error_le (by decide) (by decide) x M ω (Or.inl rfl)

end Papers.arxiv_2607_27181
