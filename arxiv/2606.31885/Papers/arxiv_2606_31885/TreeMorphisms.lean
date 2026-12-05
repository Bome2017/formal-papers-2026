module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoàv Montacute, "Halo Semantics for Modal
   Logic", arXiv:2606.31885, https://arxiv.org/abs/2606.31885, DOI:
   https://doi.org/10.4204/EPTCS.447.35. Original paper copyright (c) 2026 Yoàv Montacute,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Papers.arxiv_2606_31885.KripkeCompleteness
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2606_31885.HaloSemantics

/-!
# Cantor Derivative Morphisms and Metrizable Tree Countermodels

Formalizes classical Cantor derivative semantics, Bezhanishvili–Esakia–Gabelaia $d$-morphisms,
and the infinite metrizable (and scattered in the finite irreflexive case) tree countermodel
construction under standard Lean axioms for Yoàv Montacute, *Halo Semantics for Modal Logic*
(`arXiv:2606.31885`, version `arXiv:2606.31885v1`).

## Main declarations

- `derivedTruthSet`, `haloTruthSet_exclD_eq_derivedTruthSet`:
  classical Cantor derivative truth sets $\llbracket \varphi \rrbracket_d^{\mathcal{M}}$ and their
  exact agreement with the halo semantics under $E_d(x) = \{\mathrm{std}(x)\}$.
- `IsDMorphism`, `derivedTruthSet_preimage_of_isDMorphism`,
  `mem_derivedTruthSet_preimage_iff_satisfies`, `not_haloValidOnSpace_exclD_of_isDMorphism`:
  topological $d$-morphisms $f : X \to W$ onto Kripke frames $(W, R)$ and preservation of modal
  truth and frame countermodels.
- `BEGNode`, `begNodeProj`, `instMetricSpaceBEGNode`, `BEGSpace`, `begProj`:
  the Bezhanishvili–Esakia–Gabelaia metrizable tree space over $(W, R)$ equipped with a genuine
  `MetricSpace` structure and canonical projection onto $W$.
- `instInfiniteBEGSpace`, `begProj_surjective`, `isDMorphism_begProj`,
  `isScatteredSpace_begSpace`: infinitude, surjectivity, the $d$-morphism property for transitive
  frames, and scatteredness for finite irreflexive frames.
- `exists_infinite_metric_countermodel_K4_d`,
  `exists_infinite_scattered_metric_countermodel_GL_d`: existential infinite metrizable (and
  scattered) countermodels for formulas unprovable in $\mathsf{K4}$ and $\mathsf{GL}$.

## Source correspondence

- `main.tex` (Section 5.2, Proposition `\ref{prop:dequiv}`,
  Theorem `\ref{thm:soundd}`(ii)): `derivedTruthSet`, `haloTruthSet_exclD_eq_derivedTruthSet`,
  `IsDMorphism`, `derivedTruthSet_preimage_of_isDMorphism`.
- `main.tex` (Section 6.3, Theorem `\ref{thm:nscompleteness}`,
  Theorem `\ref{cor:GLcomplete}`): `BEGNode`, `begNodeProj`, `BEGSpace`, `begProj`,
  `isDMorphism_begProj`, `isScatteredSpace_begSpace`,
  `exists_infinite_metric_countermodel_K4_d`,
  `exists_infinite_scattered_metric_countermodel_GL_d`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2606_31885

universe u v w

section CantorDerivativeAndDMorphisms

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Classical Cantor derivative semantic extension $\llbracket \varphi \rrbracket_d^{\mathcal{M}}
\subseteq X$, interpreting $\Diamond$ as the Cantor derived-set operator `derivedSet` and $\Box$
by classical duality. -/
def derivedTruthSet (M : TopModel K X) : ModalFormula K → Set X
  | .var k => M.val k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => derivedTruthSet M φ ∩ derivedTruthSet M ψ
  | .or φ ψ => derivedTruthSet M φ ∪ derivedTruthSet M ψ
  | .neg φ => (derivedTruthSet M φ)ᶜ
  | .box φ => (derivedSet (derivedTruthSet M φ)ᶜ)ᶜ
  | .dia φ => derivedSet (derivedTruthSet M φ)

/-- Structural match expansion of `derivedTruthSet`. -/
lemma derivedTruthSet_def (M : TopModel K X) (φ : ModalFormula K) :
    derivedTruthSet M φ = match φ with
      | .var k => M.val k | .top => Set.univ | .bot => ∅
      | .and ψ χ => derivedTruthSet M ψ ∩ derivedTruthSet M χ
      | .or ψ χ => derivedTruthSet M ψ ∪ derivedTruthSet M χ
      | .neg ψ => (derivedTruthSet M ψ)ᶜ
      | .box ψ => (derivedSet (derivedTruthSet M ψ)ᶜ)ᶜ
      | .dia ψ => derivedSet (derivedTruthSet M ψ) := by
  cases φ <;> rfl

/-- Cantor derivative truth set of a propositional variable. -/
@[simp]
theorem derivedTruthSet_var (M : TopModel K X) (k : K) :
    derivedTruthSet M (.var k) = M.val k := by rfl

/-- Cantor derivative truth set of $\top$. -/
@[simp]
theorem derivedTruthSet_top (M : TopModel K X) :
    derivedTruthSet M (.top : ModalFormula K) = Set.univ := by rfl

/-- Cantor derivative truth set of $\bot$. -/
@[simp]
theorem derivedTruthSet_bot (M : TopModel K X) :
    derivedTruthSet M (.bot : ModalFormula K) = ∅ := by rfl

/-- Cantor derivative truth set of a conjunction. -/
@[simp]
theorem derivedTruthSet_and (M : TopModel K X) (φ ψ : ModalFormula K) :
    derivedTruthSet M (.and φ ψ) = derivedTruthSet M φ ∩ derivedTruthSet M ψ := by rfl

/-- Cantor derivative truth set of a disjunction. -/
@[simp]
theorem derivedTruthSet_or (M : TopModel K X) (φ ψ : ModalFormula K) :
    derivedTruthSet M (.or φ ψ) = derivedTruthSet M φ ∪ derivedTruthSet M ψ := by rfl

/-- Cantor derivative truth set of a negation. -/
@[simp]
theorem derivedTruthSet_neg (M : TopModel K X) (φ : ModalFormula K) :
    derivedTruthSet M (.neg φ) = (derivedTruthSet M φ)ᶜ := by rfl

/-- Cantor derivative truth set of $\Box \varphi$. -/
@[simp]
theorem derivedTruthSet_box (M : TopModel K X) (φ : ModalFormula K) :
    derivedTruthSet M (.box φ) = (derivedSet (derivedTruthSet M φ)ᶜ)ᶜ := by rfl

/-- Cantor derivative truth set of $\Diamond \varphi$. -/
@[simp]
theorem derivedTruthSet_dia (M : TopModel K X) (φ : ModalFormula K) :
    derivedTruthSet M (.dia φ) = derivedSet (derivedTruthSet M φ) := by rfl

/-- The halo diamond associated with $E_d(x) = \{\mathrm{std}(x)\}$ coincides with
`derivedSet`. -/
private theorem haloDiamond_exclD_eq_derivedSet (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclD ns) A = derivedSet A := by
  ext x
  exact (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty A x).symm

/-- For every polysaturated nonstandard extension, topological model, and modal formula, the halo
extension under $E_d$ equals the classical Cantor derivative truth set. -/
theorem haloTruthSet_exclD_eq_derivedTruthSet (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) :
    haloTruthSet ns (exclD ns) M φ = derivedTruthSet M φ := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box α ih =>
    rw [haloTruthSet_box_eq_neg_dia_neg]
    simp [haloDiamond_exclD_eq_derivedSet, ih]
  | dia _ ih => simp [haloDiamond_exclD_eq_derivedSet, ih]

/-- A map $f : X \to W$ from a topological space to a Kripke frame $(W, R)$ is a $d$-morphism if
for every $A \subseteq W$, the Cantor derived set of $f^{-1}(A)$ equals the preimage of the
$R$-predecessor set $\{w \in W \mid \exists v \in A,\, (w, v) \in R\}$. -/
def IsDMorphism {W : Type v} (R : SetRel W W) (f : X → W) : Prop :=
  ∀ A : Set W, derivedSet (f ⁻¹' A) = f ⁻¹' {w : W | ∃ v ∈ A, (w, v) ∈ R}

/-- Definitional expansion of `IsDMorphism`. -/
lemma isDMorphism_def {W : Type v} (R : SetRel W W) (f : X → W) :
    IsDMorphism R f =
      ∀ A : Set W, derivedSet (f ⁻¹' A) = f ⁻¹' {w : W | ∃ v ∈ A, (w, v) ∈ R} := by
  rfl

/-- Unfolding equivalence for `IsDMorphism`. -/
@[simp, grind =]
theorem isDMorphism_iff {W : Type v} {R : SetRel W W} {f : X → W} :
    IsDMorphism R f ↔
      ∀ A : Set W, derivedSet (f ⁻¹' A) = f ⁻¹' {w : W | ∃ v ∈ A, (w, v) ∈ R} := by
  exact Iff.rfl

/-- Any $d$-morphism $f : X \to W$ commutes with modal truth sets between Cantor derivative
semantics on $X$ and Kripke semantics on $(W, R)$. -/
theorem derivedTruthSet_preimage_of_isDMorphism {W : Type v} {R : SetRel W W} {f : X → W}
    (hf : IsDMorphism R f) (val : K → Set W) (φ : ModalFormula K) :
    derivedTruthSet ⟨fun k ↦ f ⁻¹' val k⟩ φ = f ⁻¹' φ.truthSet R val := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box α ih =>
    simp only [derivedTruthSet_box, ih]
    change (derivedSet (f ⁻¹' (α.truthSet R val)ᶜ))ᶜ = f ⁻¹' (ModalFormula.box α).truthSet R val
    rw [hf (α.truthSet R val)ᶜ]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      ← ModalFormula.satisfies_iff, ModalFormula.satisfies_box]
    push Not
    exact forall_congr' fun v ↦ not_imp_not
  | dia α ih =>
    simp only [derivedTruthSet_dia, ih, hf (α.truthSet R val)]
    ext x
    simp [← ModalFormula.satisfies_iff, and_comm]

/-- Pointwise truth preservation along a $d$-morphism $f : X \to W$. -/
theorem mem_derivedTruthSet_preimage_iff_satisfies {W : Type v} {R : SetRel W W} {f : X → W}
    (hf : IsDMorphism R f) (val : K → Set W) (φ : ModalFormula K) (x : X) :
    x ∈ derivedTruthSet ⟨fun k ↦ f ⁻¹' val k⟩ φ ↔ φ.Satisfies R val (f x) := by
  rw [derivedTruthSet_preimage_of_isDMorphism hf val φ]
  rfl

/-- Surjective $d$-morphisms reflect frame countermodels to topological space countermodels under
the Cantor derivative halo exclusion $E_d$. -/
theorem not_haloValidOnSpace_exclD_of_isDMorphism {W : Type v} {R : SetRel W W} {f : X → W}
    (hf : IsDMorphism R f) (hsurj : Function.Surjective f) {φ : ModalFormula K}
    (hnot : ¬ φ.ValidOnFrame R) :
    ¬ HaloValidOnSpace X (fun ns ↦ exclD ns) φ := by
  intro hvalid
  apply hnot
  rw [ModalFormula.validOnFrame_iff]
  intro val w
  obtain ⟨x, rfl⟩ := hsurj w
  let ns := canonicalExtension X
  let M : TopModel K X := ⟨fun k ↦ f ⁻¹' val k⟩
  have hsat : x ∈ haloTruthSet ns (exclD ns) M φ := hvalid ns M x
  rw [haloTruthSet_exclD_eq_derivedTruthSet ns M φ,
    mem_derivedTruthSet_preimage_iff_satisfies hf val φ x] at hsat
  exact hsat

end CantorDerivativeAndDMorphisms

section BEGTreeSpace

/-- A node in the Bezhanishvili–Esakia–Gabelaia tree space over a Kripke frame $(W, R)$,
consisting of a root world `root : W` and a finitely supported sequence `seq : ℕ → Option W` whose
active entries form an $R$-chain starting at `root`. -/
structure BEGNode (W : Type v) (R : SetRel W W) : Type v where
  /-- Root world at depth $0$. -/
  root : W
  /-- Countably indexed sequence of optional successor worlds. -/
  seq : ℕ → Option W
  /-- Finite set of active coordinate indices of `seq`. -/
  support : Finset ℕ
  /-- Membership in `support` characterizes non-`none` entries of `seq`. -/
  mem_support_iff : ∀ n : ℕ, n ∈ support ↔ seq n ≠ none
  /-- Every active entry of `seq` is an $R$-successor of `root`. -/
  root_rel : ∀ (n : ℕ) (v : W), seq n = some v → (root, v) ∈ R
  /-- Active entries of `seq` at strictly increasing indices are $R$-related. -/
  mono_rel : ∀ (m n : ℕ), m < n → ∀ (u v : W), seq m = some u → seq n = some v → (u, v) ∈ R

/-- Two `BEGNode`s with the same `root` and `seq` are equal. -/
@[ext]
theorem BEGNode.ext {W : Type v} {R : SetRel W W} {x y : BEGNode W R}
    (hroot : x.root = y.root) (hseq : x.seq = y.seq) : x = y := by
  have hsup : x.support = y.support := by
    ext n; rw [x.mem_support_iff, y.mem_support_iff, hseq]
  cases x; cases y; cases hroot; cases hseq; cases hsup; rfl

/-- Canonical terminal-world projection `begNodeProj : BEGNode W R → W`, returning `x.root` when
`x.support` is empty and the entry at `x.support.max'` when `x.support` is nonempty. -/
def begNodeProj {W : Type v} {R : SetRel W W} (x : BEGNode W R) : W :=
  if hne : x.support.Nonempty then (x.seq (x.support.max' hne)).getD x.root else x.root

/-- Definitional expansion of `begNodeProj`. -/
lemma begNodeProj_def {W : Type v} {R : SetRel W W} (x : BEGNode W R) :
    begNodeProj x =
      if hne : x.support.Nonempty then (x.seq (x.support.max' hne)).getD x.root else x.root := by
  rfl

/-- On a node with empty support, `begNodeProj` evaluates to `root`. -/
theorem begNodeProj_of_support_eq_empty {W : Type v} {R : SetRel W W} (x : BEGNode W R)
    (hempty : x.support = ∅) : begNodeProj x = x.root := by
  simp [begNodeProj, hempty]

/-- On a node with nonempty support, the entry of `seq` at `support.max'` is
`some (begNodeProj x)`. -/
theorem seq_max'_eq_some_begNodeProj {W : Type v} {R : SetRel W W} (x : BEGNode W R)
    (hne : x.support.Nonempty) : x.seq (x.support.max' hne) = some (begNodeProj x) := by
  have hne_none := (x.mem_support_iff _).mp (Finset.max'_mem x.support hne)
  cases h : x.seq (x.support.max' hne) with
  | none => exact absurd h hne_none
  | some v => simp [begNodeProj, hne, h]

/-- Depth-$0$ root node associated to a world `w : W`. -/
def begRootNode {W : Type v} {R : SetRel W W} (w : W) : BEGNode W R where
  root := w
  seq := fun _ ↦ none
  support := ∅
  mem_support_iff _ := by simp
  root_rel _ _ h := by simp at h
  mono_rel _ _ _ _ _ h _ := by simp at h

/-- `begNodeProj` sends `begRootNode w` to `w`. -/
@[simp]
theorem begNodeProj_begRootNode {W : Type v} {R : SetRel W W} (w : W) :
    begNodeProj (begRootNode (R := R) w) = w := by
  simp [begNodeProj, begRootNode]

/-- Encoding of a `BEGNode W R` into `ℕ → Option W` placing `some x.root` at index `0` and
`x.seq n` at index `n + 1`. -/
def begNodeCode {W : Type v} {R : SetRel W W} (x : BEGNode W R) : ℕ → Option W
  | 0 => some x.root
  | n + 1 => x.seq n

/-- Injectivity of the sequence encoding `begNodeCode`. -/
theorem begNodeCode_injective {W : Type v} {R : SetRel W W} :
    Function.Injective (begNodeCode (W := W) (R := R)) := fun _ _ h ↦
  BEGNode.ext (Option.some.inj (congrFun h 0)) (funext fun n ↦ congrFun h (n + 1))

/-- Ultrametric space structure on `BEGNode W R` induced from the countable discrete-factor
`PiNat` metric along `(x.root, x.seq)`. -/
noncomputable instance instMetricSpaceBEGNode {W : Type v} {R : SetRel W W} :
    MetricSpace (BEGNode W R) :=
  MetricSpace.induced begNodeCode begNodeCode_injective
    (@PiNat.metricSpaceOfDiscreteUniformity (fun _ : ℕ ↦ Option W)
      (fun _ ↦ ⊥) (fun _ ↦ bot_uniformity))

private lemma dist_begNode_le_of_agree {W : Type v} {R : SetRel W W} {x y : BEGNode W R} {N : ℕ}
    (hroot : y.root = x.root) (hseq : ∀ n < N, y.seq n = x.seq n) :
    dist y x ≤ (1 / 2 : ℝ) ^ (N + 1) := by
  refine PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr fun i hi ↦ ?_)
  cases i with
  | zero => simp [begNodeCode, hroot]
  | succ n => exact hseq n (Nat.succ_lt_succ_iff.mp hi)

private lemma root_eq_and_seq_eq_of_dist_lt {W : Type v} {R : SetRel W W} {x y : BEGNode W R}
    {M : ℕ} (h : dist x y < (1 / 2 : ℝ) ^ M) :
    x.root = y.root ∧ ∀ n < M, x.seq n = y.seq n :=
  ⟨Option.some.inj (PiNat.apply_eq_of_dist_lt h (Nat.zero_le M)),
    fun _ hn ↦ PiNat.apply_eq_of_dist_lt h (Nat.succ_le_of_lt hn)⟩

/-- The Bezhanishvili–Esakia–Gabelaia metrizable space `BEGNode W R × ℕ`, taking the product with
discrete $\mathbb{N}$ so that every nonempty Kripke frame yields an infinite metric space. -/
abbrev BEGSpace (W : Type v) (R : SetRel W W) : Type v :=
  BEGNode W R × ℕ

/-- Canonical projection `begProj : BEGSpace W R → W` forgetting the discrete $\mathbb{N}$ index
and projecting the tree node to its terminal world. -/
def begProj {W : Type v} {R : SetRel W W} (p : BEGSpace W R) : W :=
  begNodeProj p.1

/-- Definitional expansion of `begProj`. -/
lemma begProj_def {W : Type v} {R : SetRel W W} :
    begProj (W := W) (R := R) = fun p ↦ begNodeProj p.1 := by rfl

/-- Evaluation of `begProj` on a pair. -/
@[simp]
theorem begProj_apply {W : Type v} {R : SetRel W W} (p : BEGSpace W R) :
    begProj p = begNodeProj p.1 := by rfl

/-- Nonemptiness of `BEGNode W R` whenever `W` is nonempty. -/
instance instNonemptyBEGNode {W : Type v} {R : SetRel W W} [hW : Nonempty W] :
    Nonempty (BEGNode W R) :=
  hW.map begRootNode

/-- Infinitude of `BEGSpace W R` whenever `W` is nonempty. -/
instance instInfiniteBEGSpace {W : Type v} {R : SetRel W W} [Nonempty W] :
    Infinite (BEGSpace W R) :=
  Prod.infinite_of_right

/-- Surjectivity of `begProj : BEGSpace W R → W`. -/
theorem begProj_surjective {W : Type v} {R : SetRel W W} :
    Function.Surjective (begProj (W := W) (R := R)) := fun w ↦
  ⟨(begRootNode w, 0), by simp⟩

private lemma eq_and_agree_of_mem_ball_begSpace {W : Type v} {R : SetRel W W}
    {x y : BEGNode W R} {k l M : ℕ}
    (hball : (y, l) ∈ Metric.ball (x, k) (min 1 ((1 / 2 : ℝ) ^ M))) :
    l = k ∧ x.root = y.root ∧ ∀ n < M, x.seq n = y.seq n := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
  have hlk : l = k := by
    by_contra hne
    linarith [Nat.pairwise_one_le_dist hne,
      lt_of_lt_of_le hball.2 (min_le_left 1 ((1 / 2 : ℝ) ^ M))]
  have hdist : dist x y < (1 / 2 : ℝ) ^ M := by
    rw [dist_comm]
    exact lt_of_lt_of_le hball.1 (min_le_right 1 ((1 / 2 : ℝ) ^ M))
  exact ⟨hlk, root_eq_and_seq_eq_of_dist_lt hdist⟩

private def begExtendNode {W : Type v} {R : SetRel W W} [R.IsTrans]
    (x : BEGNode W R) (v : W) (hrel : (begNodeProj x, v) ∈ R)
    (N : ℕ) (hN : ∀ m ∈ x.support, m < N) : BEGNode W R where
  root := x.root
  seq n := if n = N then some v else x.seq n
  support := insert N x.support
  mem_support_iff n := by
    by_cases hn : n = N
    · subst hn; simp
    · simp [hn, x.mem_support_iff]
  root_rel n u hu := by
    by_cases hn : n = N
    · subst hn
      simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
      by_cases hne : x.support.Nonempty
      · exact R.trans (x.root_rel _ _ (seq_max'_eq_some_begNodeProj x hne)) hrel
      · rwa [← begNodeProj_of_support_eq_empty x (Finset.not_nonempty_iff_eq_empty.mp hne)]
    · simp only [hn, ↓reduceIte] at hu
      exact x.root_rel n u hu
  mono_rel m n hmn u₁ u₂ hm hn := by
    have hmN : m ≠ N := by
      rintro rfl
      simp only [hmn.ne', ↓reduceIte] at hn
      exact (lt_asymm hmn (hN n ((x.mem_support_iff n).mpr (by simp [hn])))).elim
    simp only [hmN, ↓reduceIte] at hm
    by_cases hnN : n = N
    · subst hnN
      simp only [↓reduceIte, Option.some.injEq] at hn; subst hn
      have hm_mem : m ∈ x.support := (x.mem_support_iff m).mpr (by simp [hm])
      have hne : x.support.Nonempty := ⟨m, hm_mem⟩
      rcases (Finset.le_max' x.support m hm_mem).eq_or_lt with hmeq | hlt
      · rw [hmeq] at hm
        rwa [Option.some.inj (hm.symm.trans (seq_max'_eq_some_begNodeProj x hne))]
      · exact R.trans
          (x.mono_rel m _ hlt u₁ (begNodeProj x) hm (seq_max'_eq_some_begNodeProj x hne)) hrel
    · simp only [hnN, ↓reduceIte] at hn
      exact x.mono_rel m n hmn u₁ u₂ hm hn

private lemma begNodeProj_begExtendNode {W : Type v} {R : SetRel W W} [R.IsTrans]
    (x : BEGNode W R) (v : W) (hrel : (begNodeProj x, v) ∈ R)
    (N : ℕ) (hN : ∀ m ∈ x.support, m < N) :
    begNodeProj (begExtendNode x v hrel N hN) = v := by
  let y := begExtendNode x v hrel N hN
  have hne : y.support.Nonempty := ⟨N, Finset.mem_insert_self N x.support⟩
  have hmax : y.support.max' hne = N := by
    refine le_antisymm ?_ (Finset.le_max' y.support N (Finset.mem_insert_self N x.support))
    refine Finset.max'_le y.support hne N fun m hm ↦ ?_
    exact (Finset.mem_insert.mp hm).elim Eq.le fun hm' ↦ (hN m hm').le
  have hseq := seq_max'_eq_some_begNodeProj y hne
  rw [hmax] at hseq
  simp only [y, begExtendNode, ↓reduceIte] at hseq
  exact Option.some.inj hseq.symm

private lemma begExtendNode_ne_self {W : Type v} {R : SetRel W W} [R.IsTrans]
    (x : BEGNode W R) (v : W) (hrel : (begNodeProj x, v) ∈ R)
    (N : ℕ) (hN : ∀ m ∈ x.support, m < N) :
    begExtendNode x v hrel N hN ≠ x := by
  intro heq
  have hN_not_mem : N ∉ x.support := fun hmem ↦ (lt_irrefl N) (hN N hmem)
  have hseqN : x.seq N = none := not_ne_iff.mp ((x.mem_support_iff N).not.mp hN_not_mem)
  have hcongr : (begExtendNode x v hrel N hN).seq N = x.seq N := by rw [heq]
  simp [begExtendNode, hseqN] at hcongr

/-- For every transitive Kripke frame $(W, R)$, the projection `begProj : BEGSpace W R → W` is a
topological $d$-morphism. -/
theorem isDMorphism_begProj {W : Type v} (R : SetRel W W) [R.IsTrans] :
    IsDMorphism R (begProj (W := W) (R := R)) := by
  intro A
  ext ⟨x, k⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, begProj_apply, mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro hacc
    let M : ℕ := x.support.sup id + 1
    have hr : 0 < min (1 : ℝ) ((1 / 2 : ℝ) ^ M) := lt_min zero_lt_one (by positivity)
    obtain ⟨⟨y, l⟩, ⟨hball, hyA⟩, hne⟩ := hacc _ (Metric.ball_mem_nhds _ hr)
    obtain ⟨rfl, hroot, hseq⟩ := eq_and_agree_of_mem_ball_begSpace hball
    have hyx_ne : y ≠ x := fun h ↦ hne (congrArg (·, l) h)
    obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, y.seq n ≠ x.seq n := by
      by_contra hall; push Not at hall
      exact hyx_ne (BEGNode.ext hroot.symm (funext hall))
    have hMn₀ : M ≤ n₀ := not_lt.mp fun hlt ↦ hn₀ (hseq n₀ hlt).symm
    have hn₀_not_x : n₀ ∉ x.support := fun hmem ↦
      not_lt_of_ge hMn₀ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))
    have hx_none : x.seq n₀ = none := not_ne_iff.mp ((x.mem_support_iff n₀).not.mp hn₀_not_x)
    have hy_mem : n₀ ∈ y.support := (y.mem_support_iff n₀).mpr (hx_none ▸ hn₀)
    have hy_ne : y.support.Nonempty := ⟨n₀, hy_mem⟩
    let n_max := y.support.max' hy_ne
    have hM_nmax : M ≤ n_max := hMn₀.trans (Finset.le_max' y.support n₀ hy_mem)
    have hy_proj := seq_max'_eq_some_begNodeProj y hy_ne
    refine ⟨begNodeProj y, hyA, ?_⟩
    by_cases hx_ne : x.support.Nonempty
    · let m₀ := x.support.max' hx_ne
      have hm₀_lt_M : m₀ < M := Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.max'_mem x.support hx_ne))
      have hy_m₀ : y.seq m₀ = some (begNodeProj x) := by
        rw [← hseq m₀ hm₀_lt_M]; exact seq_max'_eq_some_begNodeProj x hx_ne
      exact y.mono_rel m₀ n_max (hm₀_lt_M.trans_le hM_nmax) _ _ hy_m₀ hy_proj
    · rw [begNodeProj_of_support_eq_empty x (Finset.not_nonempty_iff_eq_empty.mp hx_ne), hroot]
      exact y.root_rel n_max (begNodeProj y) hy_proj
  · rintro ⟨v, hvA, hrel⟩ U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let N : ℕ := max N₀ (x.support.sup id + 1)
    have hN_gt : ∀ m ∈ x.support, m < N := fun m hm ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)) (le_max_right _ _)
    let y := begExtendNode x v hrel N hN_gt
    have hy_dist : dist y x ≤ (1 / 2 : ℝ) ^ (N + 1) :=
      dist_begNode_le_of_agree rfl fun n hn ↦ by simp [y, begExtendNode, hn.ne]
    have hpow_le : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        ((le_max_left N₀ _).trans (Nat.le_succ N))
    have hyU : (y, k) ∈ U := hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (hy_dist.trans hpow_le).trans_lt hN₀
    have hyA : (y, k) ∈ begProj ⁻¹' A := by
      simp only [Set.mem_preimage, begProj_apply, y, begNodeProj_begExtendNode]; exact hvA
    exact ⟨(y, k), ⟨hyU, hyA⟩,
      fun heq ↦ begExtendNode_ne_self x v hrel N hN_gt (Prod.mk.inj heq).1⟩

private lemma support_card_le_fintype_card {W : Type v} [Fintype W] {R : SetRel W W}
    [R.IsIrrefl] (x : BEGNode W R) :
    x.support.card ≤ Fintype.card W := by
  let f : x.support → W := fun n ↦
    (x.seq n.1).get (Option.isSome_iff_ne_none.mpr ((x.mem_support_iff n.1).mp n.2))
  refine (Fintype.card_coe x.support) ▸ Fintype.card_le_of_injective f fun a b hab ↦ ?_
  by_contra hne
  have ha : x.seq a.1 = some (f a) := (Option.some_get _).symm
  have hb : x.seq b.1 = some (f b) := (Option.some_get _).symm
  rw [hab] at ha
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact R.irrefl (f b) (x.mono_rel a.1 b.1 hlt (f b) (f b) ha hb)
  · exact Subtype.coe_ne_coe.mpr hne heq
  · exact R.irrefl (f b) (x.mono_rel b.1 a.1 hgt (f b) (f b) hb ha)

/-- When $W$ is finite and $R$ is irreflexive, the Bezhanishvili–Esakia–Gabelaia metrizable tree
space `BEGSpace W R` is scattered. -/
theorem isScatteredSpace_begSpace {W : Type v} [Finite W] (R : SetRel W W) [R.IsIrrefl] :
    TopologicalSpace.IsScatteredSpace (BEGSpace W R) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [TopologicalSpace.isScatteredSpace_iff]
  intro s ⟨q₀, hq₀⟩
  let C : Finset ℕ :=
    (Finset.range (Fintype.card W + 1)).filter fun c ↦ ∃ q ∈ s, q.1.support.card = c
  have hC_ne : C.Nonempty := ⟨q₀.1.support.card, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (support_card_le_fintype_card q₀.1)),
      q₀, hq₀, rfl⟩⟩
  obtain ⟨⟨x, k⟩, hxk_s, hxk_card⟩ : ∃ p ∈ s, p.1.support.card = C.max' hC_ne :=
    (Finset.mem_filter.mp (Finset.max'_mem C hC_ne)).2
  let M : ℕ := x.support.sup id + 1
  let r : ℝ := min 1 ((1 / 2 : ℝ) ^ M)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  refine ⟨(x, k), hxk_s, Metric.ball (x, k) r, Metric.isOpen_ball, ?_⟩
  ext ⟨y, l⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hball, hyl_s⟩
    obtain ⟨hlk, hroot, hseq⟩ := eq_and_agree_of_mem_ball_begSpace hball
    have hsub : x.support ⊆ y.support := fun n hn ↦ by
      have hn_lt : n < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      rw [y.mem_support_iff, ← hseq n hn_lt]
      exact (x.mem_support_iff n).mp hn
    have hy_mem_C : y.support.card ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (support_card_le_fintype_card y)),
        (y, l), hyl_s, rfl⟩
    have hcard_le : y.support.card ≤ x.support.card :=
      hxk_card ▸ Finset.le_max' C y.support.card hy_mem_C
    have hsup_eq : x.support = y.support := Finset.eq_of_subset_of_card_le hsub hcard_le
    refine Prod.ext (BEGNode.ext hroot.symm (funext fun n ↦ ?_)) hlk
    by_cases hn : n ∈ x.support
    · exact (hseq n (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))).symm
    · have hx0 : x.seq n = none := not_ne_iff.mp ((x.mem_support_iff n).not.mp hn)
      have hy0 : y.seq n = none := not_ne_iff.mp ((y.mem_support_iff n).not.mp (hsup_eq ▸ hn))
      rw [hy0, hx0]
  · intro heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨Metric.mem_ball_self hr, hxk_s⟩

/-- Every formula unprovable in $\mathsf{K4}$ is falsified under the Cantor derivative halo
exclusion $E_d$ on an infinite metric space. -/
theorem exists_infinite_metric_countermodel_K4_d {K : Type u} {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .K4 φ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Infinite X),
      ¬ HaloValidOnSpace X (fun ns ↦ exclD ns) φ := by
  obtain ⟨W, _, hneW, R, htrans, hnotValid⟩ := exists_finite_kripke_countermodel_K4 hnot
  let _ : Nonempty W := hneW
  let _ : R.IsTrans := htrans
  refine ⟨BEGSpace W R, inferInstance, inferInstance, ?_⟩
  exact not_haloValidOnSpace_exclD_of_isDMorphism (isDMorphism_begProj R) begProj_surjective
    hnotValid

/-- Every formula unprovable in $\mathsf{GL}$ is falsified under the Cantor derivative halo
exclusion $E_d$ on an infinite scattered metric space. -/
theorem exists_infinite_scattered_metric_countermodel_GL_d {K : Type u} {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .GL φ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Infinite X),
      TopologicalSpace.IsScatteredSpace X ∧ ¬ HaloValidOnSpace X (fun ns ↦ exclD ns) φ := by
  obtain ⟨W, hfinW, hneW, R, hirrefl, htrans, hnotValid⟩ :=
    exists_finite_kripke_countermodel_GL hnot
  let _ : Fintype W := hfinW
  let _ : Nonempty W := hneW
  let _ : R.IsIrrefl := hirrefl
  let _ : R.IsTrans := htrans
  refine ⟨BEGSpace W R, inferInstance, inferInstance, isScatteredSpace_begSpace R, ?_⟩
  exact not_haloValidOnSpace_exclD_of_isDMorphism (isDMorphism_begProj R) begProj_surjective
    hnotValid

end BEGTreeSpace

end Papers.arxiv_2606_31885
