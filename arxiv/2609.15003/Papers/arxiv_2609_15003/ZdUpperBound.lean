module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.AmenableLowerBound
public import Papers.arxiv_2609_15003.ZdSymmetryPattern
public import PaperLib.SetTheory.Descriptive.BorelChromatic

import PaperLib.GroupTheory.Amenable.Elementary

/-!
# Exact Value $D_B(\mathcal{G}) = n + 1$ for Free-Part Schreier Graphs of $\mathbb{Z}^d$-Shifts

Upper bound $D_B(\mathcal{G}) \le n + 1$ via separated cube recoloring and exact evaluation
$D_B(\mathcal{G}) = n + 1$ for the free-part Schreier graph of the shift action
$\mathbb{Z}^d \curvearrowright n^{\mathbb{Z}^d}$ (`1 ≤ d`, `2 ≤ n`) inside
`Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».centerSet`, `Papers.«arxiv-2609.15003».mem_centerSet_iff`,
  `Papers.«arxiv-2609.15003».centerSet_nonempty`,
  `Papers.«arxiv-2609.15003».measurableSet_mem_centerSet`,
  `Papers.«arxiv-2609.15003».mem_centerSet_smul_iff`,
  `Papers.«arxiv-2609.15003».centerSet_dist_gt`: orbit-minimum center set $\mathcal{C}(\alpha)$ of
  an $\mathbb{N}$-valued coloring on the free part of `ShiftSpace (Zd d) (Fin n)`, its
  nonemptiness, Borel measurability, shift equivariance, and Cayley-distance separation under
  power-graph proper colorings.
* `Papers.«arxiv-2609.15003».zd_upper_bound`: upper bound $D_B(\mathcal{G}) \le n + 1$ for the
  free-part Schreier graph of `Zd d ↷ ShiftSpace (Zd d) (Fin n)` when `1 ≤ d` and `2 ≤ n`.
* `Papers.«arxiv-2609.15003».hasFoelnerSets_zd`, `Papers.«arxiv-2609.15003».infinite_zd`,
  `Papers.«arxiv-2609.15003».nontrivial_cayleyAutOrigin_zd`: Følner amenability, infinitude, and
  nontriviality of $A_e(\mathbb{Z}^d)$ for `Zd d`.
* `Papers.«arxiv-2609.15003».zd_borelDistinguishingNumber_eq_of_lower_bound`,
  `Papers.«arxiv-2609.15003».zd_exact`: exact value $D_B(\mathcal{G}) = n + 1$ for `1 ≤ d` and
  `2 ≤ n`.

## Source correspondence

* Section 1, Theorem 1.3 (`main.tex:101–103`) and Section 5, Theorem 5.3 (`\label{upperbound}`,
  `main.tex:358–421`, applying Theorem 2.1 `\label{KST}`, `main.tex:132–135`, to the
  $(4 d k)$-power graph) of `arXiv:2609.15003v1`: `centerSet`, `centerSet_nonempty`,
  `measurableSet_mem_centerSet`, `mem_centerSet_smul_iff`, `centerSet_dist_gt`, `zd_upper_bound`.
* Section 5, Corollary 5.4 (`main.tex:422–427`) of `arXiv:2609.15003v1`: `hasFoelnerSets_zd`,
  `infinite_zd`, `nontrivial_cayleyAutOrigin_zd`,
  `zd_borelDistinguishingNumber_eq_of_lower_bound`, `zd_exact`.
-/

@[expose] public section

open Cardinal Finset Function MeasureTheory Set
open scoped MulAction Pointwise

namespace Papers.arxiv_2609_15003

section CenterSet

/-- Orbit-minimum center set $\mathcal{C}(\alpha) = \{g \in \mathbb{Z}^d : c(g \cdot \alpha) =
\min_{h \in \mathbb{Z}^d} c(h \cdot \alpha)\}$ associated to an $\mathbb{N}$-valued map `cNat` on
the free part of `ShiftSpace (Zd d) (Fin n)`. -/
def centerSet {d n : ℕ}
    (cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ)
    (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) : Set (Zd d) :=
  {g : Zd d | ∀ h : Zd d, cNat (g • α) ≤ cNat (h • α)}

/-- Defining membership equivalence for `centerSet`. -/
theorem mem_centerSet_iff {d n : ℕ}
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))} {g : Zd d} :
    g ∈ centerSet cNat α ↔ ∀ h : Zd d, cNat (g • α) ≤ cNat (h • α) :=
  Iff.rfl

/-- Every configuration `α` in the free part of `ShiftSpace (Zd d) (Fin n)` has a nonempty center
set `centerSet cNat α` by well-ordering of `ℕ`. -/
theorem centerSet_nonempty {d n : ℕ}
    (cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ)
    (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :
    (centerSet cNat α).Nonempty := by
  let S : Set ℕ := Set.range fun h : Zd d ↦ cNat (h • α)
  have hne : S.Nonempty := ⟨cNat ((1 : Zd d) • α), 1, rfl⟩
  obtain ⟨g, hg⟩ := Nat.sInf_mem hne
  exact ⟨g, fun h ↦ hg.trans_le (Nat.sInf_le ⟨h, rfl⟩)⟩

/-- For each fixed `g : Zd d`, `{α | g ∈ centerSet cNat α}` is Borel measurable whenever `cNat` is
measurable. -/
theorem measurableSet_mem_centerSet {d n : ℕ}
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : Measurable cNat) (g : Zd d) :
    MeasurableSet {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) |
      g ∈ centerSet cNat α} := by
  have hcnt : Countable (Zd d) := Multiplicative.ofAdd.symm.injective.countable
  have heq : {α | g ∈ centerSet cNat α} =
      ⋂ h : Zd d, {α | cNat (g • α) ≤ cNat (h • α)} := by
    ext α; simp [mem_centerSet_iff]
  rw [heq]
  refine MeasurableSet.iInter fun h ↦ ?_
  have hpair : Measurable (fun α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) ↦
      (cNat (g • α), cNat (h • α))) :=
    (hc.comp (measurable_const_smul g)).prodMk (hc.comp (measurable_const_smul h))
  exact hpair (DiscreteMeasurableSpace.forall_measurableSet {p : ℕ × ℕ | p.1 ≤ p.2})

/-- Shift equivariance of `centerSet`: `x ∈ centerSet cNat (g • α)` if and only if
`x * g ∈ centerSet cNat α`. -/
@[simp] theorem mem_centerSet_smul_iff {d n : ℕ}
    (cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ)
    (g x : Zd d) (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :
    x ∈ centerSet cNat (g • α) ↔ x * g ∈ centerSet cNat α := by
  simp only [mem_centerSet_iff, ← mul_smul]
  refine ⟨fun h h' ↦ ?_, fun h h' ↦ h (h' * g)⟩
  simpa [inv_mul_cancel_right] using h (h' * g⁻¹)

/-- Distinct elements of `centerSet cNat α` have distance strictly greater than `R` in
`SimpleGraph.rightCayley (stdGenSet d)` whenever `cNat` is a Borel proper coloring of the `R`-power
graph of the free-part Schreier graph. -/
theorem centerSet_dist_gt {d n R : ℕ}
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph R).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g₁ g₂ : Zd d} (hg₁ : g₁ ∈ centerSet cNat α) (hg₂ : g₂ ∈ centerSet cNat α)
    (hne : g₁ ≠ g₂) :
    R < (SimpleGraph.rightCayley (stdGenSet d)).dist g₁ g₂ := by
  have heq : cNat (g₁ • α) = cNat (g₂ • α) := le_antisymm (hg₁ g₂) (hg₂ g₁)
  exact dist_gt_of_not_powerGraph_adj_freePart (isSymmetricGeneratingSet_stdGenSet d) R α hne
    fun hadj ↦ hc.ne_of_adj hadj heq

private lemma centerSet_cubeAt_unique {d k n : ℕ}
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g₁ g₂ x : Zd d} (hg₁ : g₁ ∈ centerSet cNat α) (hg₂ : g₂ ∈ centerSet cNat α)
    (hx₁ : x ∈ cubeAt d k g₁) (hx₂ : x ∈ cubeAt d k g₂) :
    g₁ = g₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (disjoint_cubeAt_of_dist_gt (centerSet_dist_gt hc hg₁ hg₂ hne)) hx₁ hx₂

end CenterSet

section RecolorConstruction

private def recolorOnCube {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    (ω : ShiftSpace (Zd d) (Fin n)) (g x : Zd d) : Fin (n + 1) :=
  if x ∈ cubeBoundary d k g then Fin.last n
  else if x ∈ cubeMiddleLayer d k g then symmBreakPattern d k n (x * g⁻¹)
  else if hx : x * g⁻¹ ∈ stdCubeCore d k then
    ψ (fun u : stdCube d k ↦ ω (u.1 * g)) ⟨x * g⁻¹, hx⟩
  else Fin.castSucc (ω x)

private lemma measurable_recolorOnCube {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1))) (g x : Zd d) :
    Measurable (fun α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) ↦
      recolorOnCube ψ α.1 g x) := by
  unfold recolorOnCube
  split_ifs with hb hm hc
  · exact measurable_const
  · exact measurable_const
  · have hres : Measurable (fun α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) ↦
        (fun u : stdCube d k ↦ α.1 (u.1 * g))) :=
      measurable_pi_iff.mpr fun u ↦
        (ShiftSpace.measurable_eval (u.1 * g)).comp measurable_subtype_coe
    have henc : Measurable (fun q : stdCube d k → Fin n ↦ ψ q ⟨x * g⁻¹, hc⟩) :=
      measurable_of_countable _
    exact henc.comp hres
  · exact (measurable_of_countable Fin.castSucc).comp
      ((ShiftSpace.measurable_eval x).comp measurable_subtype_coe)

private lemma recolorOnCube_smul {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    (ω : ShiftSpace (Zd d) (Fin n)) (s g x : Zd d) :
    recolorOnCube ψ (s • ω) g x = recolorOnCube ψ ω (g * s) (x * s) := by
  have hcancel : (x * s) * (g * s)⁻¹ = x * g⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  simp only [recolorOnCube, mul_mem_cubeBoundary_mul_iff, mul_mem_cubeMiddleLayer_mul_iff,
    hcancel, ShiftSpace.smul_apply, mul_assoc]

/-- Pointwise cube-recoloring map sending a free configuration in `ShiftSpace (Zd d) (Fin n)` to
`ShiftSpace (Zd d) (Fin (n + 1))` by marking boundaries of `centerSet` cubes with `Fin.last n`,
writing `symmBreakPattern` on middle layers, and encoding full cubes on cores via `ψ`. -/
private noncomputable def recolorShift {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    (cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ)
    (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :
    ShiftSpace (Zd d) (Fin (n + 1)) :=
  ShiftSpace.ofFn fun x ↦ by
    classical
    exact if h : ∃ g ∈ centerSet cNat α, x ∈ cubeAt d k g then
      recolorOnCube ψ α.1 h.choose x
    else Fin.castSucc (α.1 x)

private lemma recolorShift_eq_of_mem_cubeAt {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g x : Zd d} (hg : g ∈ centerSet cNat α) (hx : x ∈ cubeAt d k g) :
    recolorShift ψ cNat α x = recolorOnCube ψ α.1 g x := by
  simp only [recolorShift, ShiftSpace.ofFn_apply]
  split_ifs with hex
  · obtain ⟨hg', hx'⟩ := hex.choose_spec
    rw [centerSet_cubeAt_unique hc hg' hg hx' hx]
  · exact absurd ⟨g, hg, hx⟩ hex

private lemma recolorShift_eq_of_notMem {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))} {x : Zd d}
    (hnot : ¬ ∃ g ∈ centerSet cNat α, x ∈ cubeAt d k g) :
    recolorShift ψ cNat α x = Fin.castSucc (α.1 x) := by
  simp only [recolorShift, ShiftSpace.ofFn_apply, hnot, ↓reduceDIte]

private lemma measurable_recolorShift {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat) :
    Measurable (recolorShift ψ cNat) := by
  have hcnt : Countable (Zd d) := Multiplicative.ofAdd.symm.injective.countable
  refine ShiftSpace.measurable_ofFn_comp fun x ↦ ?_
  change Measurable (fun α ↦ recolorShift ψ cNat α x)
  have hsingle : ∀ y : Fin (n + 1),
      MeasurableSet {α | recolorShift ψ cNat α x = y} := fun y ↦ by
    have heq : {α | recolorShift ψ cNat α x = y} =
        (⋃ g : {g : Zd d // x ∈ cubeAt d k g},
          {α | g.1 ∈ centerSet cNat α} ∩ {α | recolorOnCube ψ α.1 g.1 x = y}) ∪
        ((⋂ g : {g : Zd d // x ∈ cubeAt d k g}, {α | g.1 ∈ centerSet cNat α}ᶜ) ∩
          {α | Fin.castSucc (α.1 x) = y}) := by
      ext α
      simp only [Set.mem_ofPred, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff]
      by_cases hex : ∃ g ∈ centerSet cNat α, x ∈ cubeAt d k g
      · obtain ⟨g₀, hg₀, hx₀⟩ := hex
        have hval := recolorShift_eq_of_mem_cubeAt ψ hc hg₀ hx₀
        refine ⟨fun hy ↦ Or.inl ⟨⟨g₀, hx₀⟩, hg₀, hval.symm.trans hy⟩, ?_⟩
        rintro (⟨⟨g, hxg⟩, hgC, hy⟩ | ⟨hnone, _⟩)
        · rw [hval, centerSet_cubeAt_unique hc hg₀ hgC hx₀ hxg]; exact hy
        · exact absurd hg₀ (hnone ⟨g₀, hx₀⟩)
      · have hval := recolorShift_eq_of_notMem ψ hex
        refine ⟨fun hy ↦ Or.inr ⟨fun g hgC ↦ hex ⟨g.1, hgC, g.2⟩, hval.symm.trans hy⟩, ?_⟩
        rintro (⟨⟨g, hxg⟩, hgC, _⟩ | ⟨_, hy⟩)
        · exact absurd ⟨g, hgC, hxg⟩ hex
        · exact hval.trans hy
    rw [heq]
    refine MeasurableSet.union (MeasurableSet.iUnion fun g ↦ ?_) (MeasurableSet.inter ?_ ?_)
    · exact (measurableSet_mem_centerSet hc.measurable g.1).inter
        ((measurable_recolorOnCube ψ g.1 x) (measurableSet_singleton y))
    · exact MeasurableSet.iInter fun g ↦ (measurableSet_mem_centerSet hc.measurable g.1).compl
    · exact ((measurable_of_countable Fin.castSucc).comp
        ((ShiftSpace.measurable_eval x).comp measurable_subtype_coe)) (measurableSet_singleton y)
  intro S _
  have hS : (fun α ↦ recolorShift ψ cNat α x) ⁻¹' S =
      ⋃ y : {y : Fin (n + 1) // y ∈ S}, {α | recolorShift ψ cNat α x = y.1} := by
    ext α; simp
  rw [hS]
  exact MeasurableSet.iUnion fun y ↦ hsingle y.1

private lemma recolorShift_smul {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    (s : Zd d) (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :
    recolorShift ψ cNat (s • α) = s • recolorShift ψ cNat α := by
  apply ShiftSpace.ext; intro x
  rw [ShiftSpace.smul_apply]
  by_cases hex : ∃ g ∈ centerSet cNat (s • α), x ∈ cubeAt d k g
  · obtain ⟨g, hg, hx⟩ := hex
    have hgs : g * s ∈ centerSet cNat α := (mem_centerSet_smul_iff cNat s g α).mp hg
    have hxs : x * s ∈ cubeAt d k (g * s) := mul_mem_cubeAt_mul_iff.mpr hx
    rw [recolorShift_eq_of_mem_cubeAt ψ hc hg hx, recolorShift_eq_of_mem_cubeAt ψ hc hgs hxs]
    exact recolorOnCube_smul ψ α.1 s g x
  · have hex' : ¬ ∃ g' ∈ centerSet cNat α, x * s ∈ cubeAt d k g' := by
      rintro ⟨g', hg', hxs⟩
      refine hex ⟨g' * s⁻¹, ?_, ?_⟩
      · rw [mem_centerSet_smul_iff, inv_mul_cancel_right]; exact hg'
      · have hxs' : x * s ∈ cubeAt d k ((g' * s⁻¹) * s) := by
          rwa [inv_mul_cancel_right]
        exact mul_mem_cubeAt_mul_iff.mp hxs'
    rw [recolorShift_eq_of_notMem ψ hex, recolorShift_eq_of_notMem ψ hex']
    rfl

private lemma recolorShift_eq_last_on_cubeBoundary {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g x : Zd d} (hg : g ∈ centerSet cNat α) (hx : x ∈ cubeBoundary d k g) :
    recolorShift ψ cNat α x = Fin.last n := by
  rw [recolorShift_eq_of_mem_cubeAt ψ hc hg (cubeBoundary_subset_cubeAt d k g hx)]
  simp [recolorOnCube, hx]

private lemma recolorShift_eq_last_imp {d k n : ℕ} (hn : 2 ≤ n)
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {x : Zd d} (hlast : recolorShift ψ cNat α x = Fin.last n) :
    ∃ g ∈ centerSet cNat α, x ∈ cubeBoundary d k g ∪ cubeCore d k g := by
  by_cases hex : ∃ g ∈ centerSet cNat α, x ∈ cubeAt d k g
  · obtain ⟨g, hg, hx⟩ := hex
    refine ⟨g, hg, ?_⟩
    have hval := (recolorShift_eq_of_mem_cubeAt ψ hc hg hx).symm.trans hlast
    rw [← cubeBoundary_union_cubeMiddleLayer_union_cubeCore d k g] at hx
    rcases Finset.mem_union.mp hx with hbm | hcore
    · rcases Finset.mem_union.mp hbm with hbdy | hmid
      · exact Finset.mem_union_left _ hbdy
      · have hnot_bdy : x ∉ cubeBoundary d k g :=
          Finset.disjoint_right.mp (disjoint_cubeBoundary_cubeMiddleLayer d k g) hmid
        simp only [recolorOnCube, hnot_bdy, hmid, ↓reduceIte] at hval
        exact absurd hval (symmBreakPattern_ne_last hn (x * g⁻¹))
    · exact Finset.mem_union_right _ hcore
  · rw [recolorShift_eq_of_notMem ψ hex] at hlast
    exact absurd hlast (Fin.castSucc_lt_last (α.1 x)).ne

private lemma recolorShift_mem_centerSet_iff {d k n : ℕ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    (α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) (g' : Zd d) :
    (∀ u ∈ stdCubeBoundary d k, recolorShift ψ cNat α (u * g') = Fin.last n) ↔
      g' ∈ centerSet cNat α :=
  mem_centers_iff_forall_stdCubeBoundary_of_boundary_core hd hk
    (fun _ hg₁ _ hg₂ hne ↦ centerSet_dist_gt hc hg₁ hg₂ hne)
    (recolorShift ψ cNat α)
    (fun _ hx ↦ recolorShift_eq_last_imp hn ψ hc hx)
    (fun _ hg _ hx ↦ recolorShift_eq_last_on_cubeBoundary ψ hc hg hx) g'

private lemma recolorShift_hasMiddlePattern {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g : Zd d} (hg : g ∈ centerSet cNat α) :
    HasMiddlePattern d k (symmBreakPattern d k n) (recolorShift ψ cNat α) g := by
  intro h hh
  have hmem : h * g ∈ cubeMiddleLayer d k g := mul_mem_cubeMiddleLayer_iff.mpr hh
  have hnot_bdy : h * g ∉ cubeBoundary d k g :=
    Finset.disjoint_right.mp (disjoint_cubeBoundary_cubeMiddleLayer d k g) hmem
  rw [recolorShift_eq_of_mem_cubeAt ψ hc hg (cubeMiddleLayer_subset_cubeAt d k g hmem)]
  simp [recolorOnCube, hnot_bdy, hmem, mul_inv_cancel_right]

private lemma recolorShift_apply_core {d k n : ℕ}
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    {α : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))}
    {g : Zd d} (hg : g ∈ centerSet cNat α) (w : stdCubeCore d k) :
    recolorShift ψ cNat α (w.1 * g) = ψ (fun u : stdCube d k ↦ α.1 (u.1 * g)) w := by
  have hcore : w.1 * g ∈ cubeCore d k g := mul_mem_cubeCore_iff.mpr w.2
  have hnot_bdy : w.1 * g ∉ cubeBoundary d k g :=
    Finset.disjoint_right.mp (disjoint_cubeBoundary_cubeCore d k g) hcore
  have hnot_mid : w.1 * g ∉ cubeMiddleLayer d k g :=
    Finset.disjoint_right.mp (disjoint_cubeMiddleLayer_cubeCore d k g) hcore
  have hw_eq : (w.1 * g) * g⁻¹ = w.1 := mul_inv_cancel_right w.1 g
  rw [recolorShift_eq_of_mem_cubeAt ψ hc hg (cubeCore_subset_cubeAt d k g hcore)]
  simp only [recolorOnCube, hnot_bdy, hnot_mid, ↓reduceIte, hw_eq, w.2, ↓reduceDIte]

private lemma recolorShift_injective {d k n : ℕ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hn : 2 ≤ n)
    {ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1))} (hψ : Injective ψ)
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat) :
    Injective (recolorShift ψ cNat) := by
  intro α₁ α₂ hφ
  have hC : centerSet cNat α₁ = centerSet cNat α₂ := by
    ext g'
    rw [← recolorShift_mem_centerSet_iff hd hk hn ψ hc α₁ g',
      ← recolorShift_mem_centerSet_iff hd hk hn ψ hc α₂ g', hφ]
  apply Subtype.ext
  apply ShiftSpace.ext; intro z
  by_cases hex : ∃ g ∈ centerSet cNat α₁, z ∈ cubeAt d k g
  · obtain ⟨g, hg₁, hz⟩ := hex
    have hg₂ : g ∈ centerSet cNat α₂ := hC ▸ hg₁
    have hblock : (fun u : stdCube d k ↦ α₁.1 (u.1 * g)) =
        (fun u : stdCube d k ↦ α₂.1 (u.1 * g)) := by
      apply hψ
      funext w
      rw [← recolorShift_apply_core ψ hc hg₁ w, ← recolorShift_apply_core ψ hc hg₂ w, hφ]
    have hzg : z * g⁻¹ ∈ stdCube d k := mem_cubeAt_iff.mp hz
    have heval := congrFun hblock ⟨z * g⁻¹, hzg⟩
    simpa [inv_mul_cancel_right] using heval
  · have hex₂ : ¬ ∃ g ∈ centerSet cNat α₂, z ∈ cubeAt d k g := hC ▸ hex
    have hval : recolorShift ψ cNat α₁ z = recolorShift ψ cNat α₂ z :=
      congrArg (fun β : ShiftSpace (Zd d) (Fin (n + 1)) ↦ β z) hφ
    rw [recolorShift_eq_of_notMem ψ hex, recolorShift_eq_of_notMem ψ hex₂] at hval
    exact Fin.castSucc_injective n hval

private lemma recolorShift_ne_cayleyAutOrigin_smul {d k n : ℕ}
    (hd : 1 ≤ d) (hn : 2 ≤ n) (hk : max 6 (3 * d + 2) < k)
    (ψ : (stdCube d k → Fin n) → (stdCubeCore d k → Fin (n + 1)))
    {cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ}
    (hc : ((MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).powerGraph (4 * d * k)).IsBorelProperColoring cNat)
    (γ : CayleyAutOrigin (Zd d) (stdGenSet d)) (hγ : γ ≠ 1)
    (α β : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :
    recolorShift ψ cNat α ≠ γ • recolorShift ψ cNat β := by
  intro heq
  have hk2 : 2 ≤ k := by have := (le_max_left 6 (3 * d + 2)).trans_lt hk; omega
  obtain ⟨g, hg⟩ := centerSet_nonempty cNat β
  have hbdy_smul : ∀ u ∈ stdCubeBoundary d k,
      (γ • recolorShift ψ cNat β) (u * γ.1 g) = Fin.last n :=
    cayleyAut_smul_eq_on_stdCubeBoundary γ (recolorShift ψ cNat β) g (Fin.last n)
      (fun _ hx ↦ recolorShift_eq_last_on_cubeBoundary ψ hc hg hx)
  have hγg_mem : γ.1 g ∈ centerSet cNat α :=
    (recolorShift_mem_centerSet_iff hd hk2 hn ψ hc α (γ.1 g)).mp
      (fun u hu ↦ heq ▸ hbdy_smul u hu)
  have hp_α := recolorShift_hasMiddlePattern ψ hc hγg_mem
  have hp_β := recolorShift_hasMiddlePattern ψ hc hg
  exact not_hasMiddlePattern_cayleyAut_smul hd (by omega) hk hγ hp_β (heq ▸ hp_α)

end RecolorConstruction

section MainUpperBound

/-- For `1 ≤ d` and `2 ≤ n`, the Borel distinguishing number of the free-part Schreier graph of
`Zd d ↷ ShiftSpace (Zd d) (Fin n)` with respect to `stdGenSet d` is at most `n + 1`. -/
theorem zd_upper_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).borelDistinguishingNumber ≤ ((n + 1 : ℕ) : Cardinal.{0}) := by
  classical
  have hcnt : Countable (Zd d) := Multiplicative.ofAdd.symm.injective.countable
  have hSB_free : StandardBorelSpace (MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n))) :=
    MulAction.freePart_standardBorelSpace
  obtain ⟨k, hk_even, hk_gt, hpow⟩ := exists_even_cubeSide hd hn
  have hk4 : 4 ≤ k := by have := (le_max_left 6 (3 * d + 2)).trans_lt hk_gt; omega
  obtain ⟨ψ, hψ⟩ := exists_core_encoding hk_even hk4 hpow
  let G := MulAction.freePartSchreierGraph (Zd d) (stdGenSet d) (ShiftSpace (Zd d) (Fin n))
  have hB : G.IsBorelGraph :=
    MulAction.freePartSchreierGraph_isBorelGraph (stdGenFinset d).countable_toSet
  have hΔ : G.HasBoundedDegree ((stdGenFinset d ∪ (stdGenFinset d)⁻¹).card) :=
    MulAction.freePartSchreierGraph_hasBoundedDegree (stdGenFinset d)
  have hχ := SimpleGraph.IsBorelGraph.borelChromaticNumber_powerGraph_le hB hΔ (4 * d * k)
  obtain ⟨c, hc⟩ := SimpleGraph.borelChromaticNumber_le_natCast_iff.mp hχ
  let cNat : MulAction.freePart (Zd d) (ShiftSpace (Zd d) (Fin n)) → ℕ := Fin.val ∘ c
  have hcNat : (G.powerGraph (4 * d * k)).IsBorelProperColoring cNat :=
    hc.comp_injective (measurable_of_countable Fin.val) Fin.val_injective
  refine SimpleGraph.borelDistinguishingNumber_le_natCast_iff.mpr
    ⟨fun α ↦ recolorShift ψ cNat α 1, ?_⟩
  exact isBorelDistinguishingColoring_freePartSchreierGraph_eval_one
    (isSymmetricGeneratingSet_stdGenSet d) (measurable_recolorShift ψ hcNat)
    (recolorShift_smul ψ hcNat) (recolorShift_injective hd (by omega) hn hψ hcNat)
    (recolorShift_ne_cayleyAutOrigin_smul hd hn hk_gt ψ hcNat)

/-- The group `Zd d` admits counting-measure Følner sets for every `d : ℕ`. -/
theorem hasFoelnerSets_zd (d : ℕ) : TauCeti.HasFoelnerSets (Zd d) :=
  (Group.IsElementaryAmenable.of_commGroup (G := Zd d)).hasFoelnerSets

/-- For `1 ≤ d`, the group `Zd d` is infinite. -/
theorem infinite_zd {d : ℕ} (hd : 1 ≤ d) : Infinite (Zd d) :=
  Infinite.of_injective (fun z : ℤ ↦ Multiplicative.ofAdd (z • stdBasis d ⟨0, hd⟩)) fun z₁ z₂ h ↦ by
    have h0 := congrArg (fun g : Zd d ↦ Multiplicative.toAdd g ⟨0, hd⟩) h
    simpa [stdBasis_apply_self] using h0

/-- For `1 ≤ d`, the origin-fixing Cayley automorphism group `CayleyAutOrigin (Zd d) (stdGenSet d)`
is nontrivial, witnessed by coordinatewise inversion `negAut d`. -/
theorem nontrivial_cayleyAutOrigin_zd {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (CayleyAutOrigin (Zd d) (stdGenSet d)) :=
  ⟨⟨1, negAut d, (negAut_ne_one hd).symm⟩⟩

/-- Combining `zd_upper_bound` with a matching lower bound `n + 1 ≤ D_B(𝒢)` yields
`D_B(𝒢) = n + 1` for `1 ≤ d` and `2 ≤ n`. -/
theorem zd_borelDistinguishingNumber_eq_of_lower_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (h_lb : ((n + 1 : ℕ) : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
        (ShiftSpace (Zd d) (Fin n))).borelDistinguishingNumber) :
    (MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).borelDistinguishingNumber = ((n + 1 : ℕ) : Cardinal.{0}) :=
  le_antisymm (zd_upper_bound hd hn) h_lb

/-- For `1 ≤ d` and `2 ≤ n`, the Borel distinguishing number of the free-part Schreier graph of
`Zd d ↷ ShiftSpace (Zd d) (Fin n)` with respect to `stdGenSet d` equals `n + 1`. -/
theorem zd_exact {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (MulAction.freePartSchreierGraph (Zd d) (stdGenSet d)
      (ShiftSpace (Zd d) (Fin n))).borelDistinguishingNumber = ((n + 1 : ℕ) : Cardinal.{0}) := by
  have : Countable (Zd d) := Multiplicative.ofAdd.symm.injective.countable
  have : Infinite (Zd d) := infinite_zd hd
  exact zd_borelDistinguishingNumber_eq_of_lower_bound hd hn
    (amenable_lower_bound_two (hasFoelnerSets_zd d) (isSymmetricGeneratingSet_stdGenSet d)
      (nontrivial_cayleyAutOrigin_zd hd) hn)

end MainUpperBound

end Papers.arxiv_2609_15003
