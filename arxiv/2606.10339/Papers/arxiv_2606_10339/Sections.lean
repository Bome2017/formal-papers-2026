module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "A Constructive Version
   of Ekeland's Variational Principle", arXiv:2606.10339, https://arxiv.org/abs/2606.10339.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Defs.Sequences
public import Papers.arxiv_2606_10339.Defs

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Lower Sections, Compactness, and Nested Compact Sequences

Preliminary propositions and corollaries from Section 2 of Douglas S. Bridges,
*A Constructive Version of Ekeland's Variational Principle* (`arXiv:2606.10339`), covering
closedness of epigraphs and lower sections under sequential continuity, compactness of lower
sections on compact metric spaces, compactness of closed balls and local compactness of lower
sections on locally compact metric spaces, stability under metric perturbation
$x \mapsto f(x) + c\rho(x, a)$, nested decreasing sequences of compact sets with vanishing
diameter, and the Brouwerian counterexample reducing `LLPO` to uninhabitedness of nested
compact intersections when diameters do not tend to zero.

## Main declarations

- `Papers.arxiv_2606_10339.proposition_may12p1_epigraph` and
  `Papers.arxiv_2606_10339.proposition_may12p1_lowerSection`: closedness of $\mathsf{epi}(f)$
  in $X \times \mathbb{R}$ and of $\mathsf{L}(f, \lambda)$ in $X$ for sequentially continuous $f$.
- `Papers.arxiv_2606_10339.proposition_bisha`: compactness of $\mathsf{L}(f, \lambda)$ for all
  but countably many $\lambda > \inf f$ on a compact metric space.
- `Papers.arxiv_2606_10339.corollary_may26c1`: compactness of $\overline{B}_X(a, r)$ for all
  but countably many $r > 0$ on a locally compact metric space.
- `Papers.arxiv_2606_10339.proposition_may23p1`: local compactness of $\mathsf{L}(f, \lambda)$
  for all but countably many $\lambda > \inf f$ on a locally compact metric space.
- `Papers.arxiv_2606_10339.corollary_may25c3`: existence of $\inf_x (f(x) + c\rho(x, a))$ and
  compactness of its lower sections for all but countably many $\lambda > \inf g$.
- `Papers.arxiv_2606_10339.proposition_may04p1`: convergence of selections from a decreasing
  sequence of compact sets with $\mathsf{diam}(K_n) \to 0$ to the unique point in $\bigcap_n K_n$.
- `Papers.arxiv_2606_10339.llpo_of_nested_compact_inter_nonempty`: Brouwerian reduction of
  `LLPO` to uninhabitedness of nested compact intersections without vanishing diameter.

## Source correspondence

- Proposition `\label{may12p1}` (`ArXiv_EKELAND_100626.tex`, lines 276–298).
- Proposition `\label{Bisha}` (`ArXiv_EKELAND_100626.tex`, lines 314–319).
- Corollary `\label{may26c1}` (`ArXiv_EKELAND_100626.tex`, lines 333–336).
- Proposition `\label{may23p1}` (`ArXiv_EKELAND_100626.tex`, lines 338–372).
- Corollary `\label{may25c3}` (`ArXiv_EKELAND_100626.tex`, lines 374–401).
- Proposition `\label{may04p1}` (`ArXiv_EKELAND_100626.tex`, lines 418–492) and Footnote 6
  (lines 429–453).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10339

open Filter Topology

universe u

section Closedness

variable {X : Type u} [MetricSpace X]

/-- Proposition (`\label{may12p1}`, part (i)): if $f : X \to \mathbb{R}$ is sequentially
continuous on a metric space $X$, then $\mathsf{epi}(f)$ is closed in $X \times \mathbb{R}$. -/
theorem proposition_may12p1_epigraph {f : X → ℝ} (hf : SeqContinuous f) :
    IsClosed (epigraph f) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hf1 : Tendsto (fun n ↦ f (u n).1) atTop (𝓝 (f p.1)) := hf h1
  rw [mem_epigraph_iff]
  exact le_of_tendsto_of_tendsto' hf1 h2 fun n ↦ mem_epigraph_iff.mp (hu n)

/-- Proposition (`\label{may12p1}`, part (ii)): if $f : X \to \mathbb{R}$ is sequentially
continuous on a metric space $X$, then every lower section $\mathsf{L}(f, \lambda)$ is closed
in $X$. -/
theorem proposition_may12p1_lowerSection {f : X → ℝ} (hf : SeqContinuous f) (lam : ℝ) :
    IsClosed (lowerSection f lam) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  rw [mem_lowerSection_iff]
  exact le_of_tendsto' (hf hlim) fun n ↦ mem_lowerSection_iff.mp (hu n)

end Closedness

section CompactAndLocallyCompactSections

variable {X : Type u} [MetricSpace X]

/-- A continuous real-valued function on an inhabited compact metric space has a real infimum. -/
theorem hasRealInfimum_range_of_compactSpace [Nonempty X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    HasRealInfimum (Set.range f) := by
  refine hasRealInfimum_iff.mpr ⟨Set.range_nonempty f, ?_⟩
  exact (isCompact_range hf).bddBelow

/-- On an inhabited compact metric space, every lower section $\mathsf{L}(f, \lambda)$ with
$\lambda > \inf f$ is Bishop-compact. -/
theorem isBishopCompact_lowerSection_of_compactSpace [Nonempty X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) {lam : ℝ} (hlam : sInf (Set.range f) < lam) :
    IsBishopCompact (lowerSection f lam) := by
  have hbdd : BddBelow (Set.range f) := (isCompact_range hf).bddBelow
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hlam
  refine isBishopCompact_iff.mpr ⟨⟨x₀, le_of_lt hx₀⟩, ?_⟩
  exact (proposition_may12p1_lowerSection hf.seqContinuous lam).isCompact

/-- Proposition: if $X$ is an inhabited compact metric space and
$f : X \to \mathbb{R}$ is continuous, then $\mathsf{L}(f, \lambda)$ is compact for all but
countably many $\lambda > \inf f$. -/
theorem proposition_bisha [Nonempty X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    HoldsAllButCountablyMany
      (fun lam : ℝ ↦ sInf (Set.range f) < lam → IsBishopCompact (lowerSection f lam)) :=
  holdsAllButCountablyMany_of_forall fun _ hlam ↦
    isBishopCompact_lowerSection_of_compactSpace hf hlam

/-- Corollary: if $X$ is a locally compact metric space and $a \in X$, then
$\overline{B}_X(a, r)$ is compact for all but countably many $r > 0$. -/
theorem corollary_may26c1 [ProperSpace X] (a : X) :
    HoldsAllButCountablyMany (fun r : ℝ ↦ 0 < r → IsBishopCompact (Metric.closedBall a r)) :=
  holdsAllButCountablyMany_of_forall fun r hr ↦
    isBishopCompact_iff.mpr
      ⟨⟨a, Metric.mem_closedBall_self (le_of_lt hr)⟩, isCompact_closedBall a r⟩

/-- Proposition: if $f : X \to \mathbb{R}$ is continuous on a locally compact
metric space $X$, $\inf f$ exists in $\mathbb{R}$, and $a \in X$, then $\mathsf{L}(f, \lambda)$
is locally compact for all but countably many $\lambda > \inf f$. -/
theorem proposition_may23p1 [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hinf : HasRealInfimum (Set.range f)) (a : X) :
    HoldsAllButCountablyMany
      (fun lam : ℝ ↦ sInf (Set.range f) < lam → IsBishopLocallyCompact (lowerSection f lam)) := by
  obtain ⟨hne, hbdd⟩ := hasRealInfimum_iff.mp hinf
  refine holdsAllButCountablyMany_of_forall fun lam hlam ↦ ?_
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_csInf_lt hne hlam
  have hclosed : IsClosed (lowerSection f lam) :=
    proposition_may12p1_lowerSection hf.seqContinuous lam
  refine ⟨⟨x₀, le_of_lt hx₀⟩, fun B hBsub hBbdd ↦ ?_⟩
  obtain ⟨R, hRsub⟩ := (hBbdd.insert x₀).subset_closedBall a
  let K := Metric.closedBall a R ∩ lowerSection f lam
  refine ⟨K, Set.inter_subset_right, isBishopCompact_iff.mpr ?_, ?_⟩
  · refine ⟨⟨x₀, hRsub (Set.mem_insert x₀ B), le_of_lt hx₀⟩, ?_⟩
    exact (isCompact_closedBall a R).inter_right hclosed
  · exact Set.subset_inter ((Set.subset_insert x₀ B).trans hRsub) hBsub

/-- Auxiliary existence of infimum for $g(x) = f(x) + c\rho(x, a)$ when $\inf f$ exists and
$c > 0$. -/
theorem hasRealInfimum_add_mul_dist {f : X → ℝ} (hinf : HasRealInfimum (Set.range f))
    (a : X) {c : ℝ} (hc : 0 < c) :
    HasRealInfimum (Set.range (fun x : X ↦ f x + c * dist x a)) := by
  obtain ⟨_, m, hm⟩ := hasRealInfimum_iff.mp hinf
  refine hasRealInfimum_iff.mpr ⟨⟨f a + c * dist a a, a, rfl⟩, ⟨m, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  have hfx : m ≤ f x := hm ⟨x, rfl⟩
  have hdist : 0 ≤ c * dist x a := mul_nonneg (le_of_lt hc) dist_nonneg
  linarith

/-- On a locally compact metric space, every lower section $\mathsf{L}(g, \lambda)$ of
$g(x) = f(x) + c\rho(x, a)$ with $\lambda > \inf g$ is Bishop-compact. -/
theorem isBishopCompact_lowerSection_add_mul_dist [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hinf : HasRealInfimum (Set.range f))
    (a : X) {c : ℝ} (hc : 0 < c) {lam : ℝ}
    (hlam : sInf (Set.range (fun x : X ↦ f x + c * dist x a)) < lam) :
    IsBishopCompact (lowerSection (fun x : X ↦ f x + c * dist x a) lam) := by
  let g : X → ℝ := fun x ↦ f x + c * dist x a
  have hgcont : Continuous g :=
    hf.add (continuous_const.mul (continuous_id.dist continuous_const))
  have hginf : HasRealInfimum (Set.range g) := hasRealInfimum_add_mul_dist hinf a hc
  obtain ⟨hgne, _⟩ := hasRealInfimum_iff.mp hginf
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_csInf_lt hgne hlam
  obtain ⟨_, m, hm⟩ := hasRealInfimum_iff.mp hinf
  have hclosed : IsClosed (lowerSection g lam) :=
    proposition_may12p1_lowerSection hgcont.seqContinuous lam
  have hsubBall : lowerSection g lam ⊆ Metric.closedBall a ((lam - m) / c) := by
    intro x hx
    rw [Metric.mem_closedBall, le_div_iff₀ hc]
    have hfx : m ≤ f x := hm ⟨x, rfl⟩
    have hgx : f x + c * dist x a ≤ lam := mem_lowerSection_iff.mp hx
    linarith [mul_comm c (dist x a)]
  refine isBishopCompact_iff.mpr ⟨⟨x₀, le_of_lt hx₀⟩, ?_⟩
  exact (isCompact_closedBall a ((lam - m) / c)).of_isClosed_subset hclosed hsubBall

/-- Corollary: if $f : X \to \mathbb{R}$ is continuous on a locally compact
metric space $X$, $\inf f$ exists, $a \in X$, and $c > 0$, then $g(x) = f(x) + c\rho(x, a)$
has a real infimum and $\mathsf{L}(g, \lambda)$ is compact for all but countably many
$\lambda > \inf g$. -/
theorem corollary_may25c3 [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hinf : HasRealInfimum (Set.range f))
    (a : X) {c : ℝ} (hc : 0 < c) :
    HasRealInfimum (Set.range (fun x : X ↦ f x + c * dist x a)) ∧
      HoldsAllButCountablyMany
        (fun lam : ℝ ↦
          sInf (Set.range (fun x : X ↦ f x + c * dist x a)) < lam →
            IsBishopCompact (lowerSection (fun x : X ↦ f x + c * dist x a) lam)) :=
  ⟨hasRealInfimum_add_mul_dist hinf a hc,
    holdsAllButCountablyMany_of_forall fun _ hlam ↦
      isBishopCompact_lowerSection_add_mul_dist hf hinf a hc hlam⟩

end CompactAndLocallyCompactSections

section NestedCompactSequences

variable {X : Type u} [MetricSpace X]

/-- Proposition (`\label{may04p1}`, constructive existence/convergence form): if $(K_n)_{n \ge 0}$
is a decreasing sequence of compact subsets of a metric space $X$ with
$\mathsf{diam}(K_n) \to 0$ and $x_n \in K_n$ for all $n$, then $(x_n)$ converges to a unique
point $\xi \in \bigcap_{n \ge 0} K_n$. -/
theorem proposition_may04p1_exists {K : ℕ → Set X}
    (hKcomp : ∀ n : ℕ, IsBishopCompact (K n))
    (hKanti : Antitone K)
    (hdiam : Tendsto (fun n : ℕ ↦ Metric.diam (K n)) atTop (𝓝 0))
    {x : ℕ → X} (hx : ∀ n : ℕ, x n ∈ K n) :
    ∃ ξ : X, (∀ n : ℕ, ξ ∈ K n) ∧ Tendsto x atTop (𝓝 ξ) ∧
      ∀ η : X, (∀ n : ℕ, η ∈ K n) → η = ξ := by
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiam ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hxm : x m ∈ K N := hKanti hm (hx m)
    have hxn : x n ∈ K N := hKanti hn (hx n)
    have hK0comp : IsCompact (K N) := (isBishopCompact_iff.mp (hKcomp N)).2
    have hle : dist (x m) (x n) ≤ Metric.diam (K N) :=
      Metric.dist_le_diam_of_mem hK0comp.isBounded hxm hxn
    have hdiamN : Metric.diam (K N) < ε := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h0
      exact h0
    exact lt_of_le_of_lt hle hdiamN
  have hcomplete0 : IsComplete (K 0) := (hKcomp 0).2
  have hx0 : ∀ n : ℕ, x n ∈ K 0 := fun n ↦ hKanti (Nat.zero_le n) (hx n)
  obtain ⟨ξ, _, hlim⟩ := cauchySeq_tendsto_of_isComplete hcomplete0 hx0 hcauchy
  have hξ_mem : ∀ N : ℕ, ξ ∈ K N := by
    intro N
    have hclosedN : IsClosed (K N) := (isBishopCompact_iff.mp (hKcomp N)).2.isClosed
    refine hclosedN.mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hKanti hn (hx n)
  refine ⟨ξ, hξ_mem, hlim, fun η hη ↦ ?_⟩
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiam ε hε
  have hKNcomp : IsCompact (K N) := (isBishopCompact_iff.mp (hKcomp N)).2
  have hle : dist η ξ ≤ Metric.diam (K N) :=
    Metric.dist_le_diam_of_mem hKNcomp.isBounded (hη N) (hξ_mem N)
  have hdiamN : Metric.diam (K N) < ε := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h0
    exact h0
  linarith

/-- Proposition: $(x_n)_{n \ge 0}$ converges to the unique point $\xi$ in
$\bigcap_{n \ge 0} K_n$. -/
theorem proposition_may04p1 {K : ℕ → Set X}
    (hKcomp : ∀ n : ℕ, IsBishopCompact (K n))
    (hKanti : Antitone K)
    (hdiam : Tendsto (fun n : ℕ ↦ Metric.diam (K n)) atTop (𝓝 0))
    {x : ℕ → X} (hx : ∀ n : ℕ, x n ∈ K n) :
    ∃! ξ : X, ξ ∈ ⋂ n : ℕ, K n ∧ Tendsto x atTop (𝓝 ξ) := by
  obtain ⟨ξ, hξmem, hξlim, hξuniq⟩ := proposition_may04p1_exists hKcomp hKanti hdiam hx
  refine ⟨ξ, ⟨Set.mem_iInter.mpr hξmem, hξlim⟩, ?_⟩
  rintro η ⟨hηmem, _⟩
  exact hξuniq η (Set.mem_iInter.mp hηmem)

/-- A binary sequence with at most one term equal to $1$: $a_n \in \{0, 1\}$ and $a_m a_n = 0$
whenever $m \neq n$. -/
@[expose] def IsAtMostOneBinarySeq (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, a n = 0 ∨ a n = 1) ∧ ∀ m n : ℕ, m ≠ n → a m * a n = 0

/-- The Lesser Limited Principle of Omniscience (`LLPO`): for any binary sequence with at most
one $1$, either all even-indexed terms vanish or all odd-indexed terms vanish. -/
@[expose] def LLPO : Prop :=
  ∀ a : ℕ → ℕ, IsAtMostOneBinarySeq a →
    (∀ n : ℕ, Even n → a n = 0) ∨ (∀ n : ℕ, Odd n → a n = 0)

/-- The Brouwerian sequence of compact subsets of $\{0, 1\} \subset \mathbb{R}$ from Footnote 6
of `arXiv:2606.10339`: $K_n = \{0, 1\}$ if $a_k = 0$ for all $k \le n$; $K_n = \{0\}$ if some
even $k \le n$ has $a_k = 1$; and $K_n = \{1\}$ if some odd $k \le n$ has $a_k = 1$. -/
noncomputable def brouwerianCompactSeq (a : ℕ → ℕ) (n : ℕ) : Set ℝ := by
  classical
  exact if ∃ k ≤ n, a k = 1 ∧ Even k then {(0 : ℝ)}
    else if ∃ k ≤ n, a k = 1 ∧ Odd k then {(1 : ℝ)}
    else {(0 : ℝ), (1 : ℝ)}

theorem brouwerianCompactSeq_isBishopCompact (a : ℕ → ℕ) (n : ℕ) :
    IsBishopCompact (brouwerianCompactSeq a n) := by
  classical
  unfold brouwerianCompactSeq
  split_ifs with h1 h2
  · exact isBishopCompact_iff.mpr ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
  · exact isBishopCompact_iff.mpr ⟨Set.singleton_nonempty 1, isCompact_singleton⟩
  · exact isBishopCompact_iff.mpr
      ⟨⟨0, Set.mem_insert 0 _⟩, isCompact_singleton.insert 0⟩

theorem brouwerianCompactSeq_antitone {a : ℕ → ℕ} (ha : IsAtMostOneBinarySeq a) :
    Antitone (brouwerianCompactSeq a) := by
  intro m n hmn x hx
  classical
  unfold brouwerianCompactSeq at hx ⊢
  split_ifs at hx ⊢ with hm1 hn1 hn2 hm2 hn1' hn2'
  · exact hx
  · exfalso
    obtain ⟨k, hkm, hak, hkeven⟩ := hm1
    exact hn1 ⟨k, le_trans hkm hmn, hak, hkeven⟩
  · exfalso
    obtain ⟨k, hkm, hak, hkeven⟩ := hm1
    exact hn1 ⟨k, le_trans hkm hmn, hak, hkeven⟩
  · exfalso
    obtain ⟨k₁, _, hak₁, hk₁even⟩ := hn1'
    obtain ⟨k₂, _, hak₂, hk₂odd⟩ := hm2
    have hne : k₁ ≠ k₂ := fun h ↦ by subst h; exact Nat.not_even_iff_odd.mpr hk₂odd hk₁even
    have hmul := ha.2 k₁ k₂ hne
    rw [hak₁, hak₂] at hmul
    norm_num at hmul
  · exact hx
  · exfalso
    obtain ⟨k, hkm, hak, hkodd⟩ := hm2
    exact hn2' ⟨k, le_trans hkm hmn, hak, hkodd⟩
  · simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_insert 0 _
  · simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  · exact hx

/-- Footnote 6 Brouwerian counterexample: if every decreasing sequence of inhabited compact subsets
of $\mathbb{R}$ has an inhabited intersection (dropping $\mathsf{diam}(K_n) \to 0$ from
Proposition `\label{may04p1}`), then `LLPO` follows. -/
theorem llpo_of_nested_compact_inter_nonempty
    (h : ∀ K : ℕ → Set ℝ, (∀ n, IsBishopCompact (K n)) → Antitone K →
      (⋂ n : ℕ, K n).Nonempty) :
    LLPO := by
  intro a ha
  obtain ⟨ξ, hξ⟩ := h (brouwerianCompactSeq a)
    (brouwerianCompactSeq_isBishopCompact a) (brouwerianCompactSeq_antitone ha)
  rw [Set.mem_iInter] at hξ
  rcases lt_trichotomy 0 ξ with hpos | rfl | hneg
  · left
    intro n hneven
    rcases ha.1 n with h0 | h1
    · exact h0
    · exfalso
      have hmem := hξ n
      classical
      unfold brouwerianCompactSeq at hmem
      have hev : ∃ k ≤ n, a k = 1 ∧ Even k := ⟨n, le_rfl, h1, hneven⟩
      simp only [hev, ↓reduceIte, Set.mem_singleton_iff] at hmem
      linarith
  · right
    intro n hnodd
    rcases ha.1 n with h0 | h1
    · exact h0
    · exfalso
      have hmem := hξ n
      classical
      unfold brouwerianCompactSeq at hmem
      have hnoeven : ¬ ∃ k ≤ n, a k = 1 ∧ Even k := by
        rintro ⟨k, _, hak, hkeven⟩
        have hne : k ≠ n := fun h ↦ by subst h; exact Nat.not_even_iff_odd.mpr hnodd hkeven
        have hmul := ha.2 k n hne
        rw [hak, h1] at hmul
        norm_num at hmul
      have hodd : ∃ k ≤ n, a k = 1 ∧ Odd k := ⟨n, le_rfl, h1, hnodd⟩
      simp only [hnoeven, hodd, ↓reduceIte, Set.mem_singleton_iff] at hmem
      norm_num at hmem
  · exfalso
    have hmem := hξ 0
    classical
    unfold brouwerianCompactSeq at hmem
    split_ifs at hmem <;> simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hmem <;>
      rcases hmem with rfl | rfl <;> linarith

end NestedCompactSequences

end Papers.arxiv_2606_10339
