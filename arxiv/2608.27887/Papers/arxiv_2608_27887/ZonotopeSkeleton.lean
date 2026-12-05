module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_27887.CommonEigenspaces
public import Papers.arxiv_2608_27887.CycleZonotope

/-!
# Cycle Zonotope Extreme Points, 1-Skeleton Isomorphism with $\hat{\hat{Q}}_n$, and Spectra

This module completes the formalization of Section 1 of Jang Soo Kim,
Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes*
(`arXiv:2608.27887v1`), establishing the Escobar–McWhirter vertex bijection and 1-skeleton
isomorphism (`\cite[Cor.~3.7]{escobarmcwhirter}`) between the cycle graphical zonotope $Z_{n-1}$
and the twice-punctured hypercube $\hat{\hat{Q}}_n$:

1. **Extreme points and $n = 1$ sharpness contrast**: for $2 \le n$,
   `(cycleZonotope n).extremePoints ℝ` coincides with singleton maximizing exposed faces and is in
   canonical bijection (`twicePuncturedCubeEquivExtremePoints`) with `TwicePuncturedZModCube n` via
   $u \mapsto \sum_{i : u_i = 1} v_i$ (contrasted with $n = 1$, where `cycleZonotope 1 = {0}` has
   $1$ extreme point while `TwicePuncturedZModCube 1` is empty).
2. **Boundary 1-skeleton isomorphism and spectral transfer**: `cycleZonotopeGraph n` joins distinct
   extreme points whose closed segment is a proper maximizing exposed face. For $3 \le n$, every
   segment face is automatically proper (`cycleZonotopeGraph_adj_iff_of_three_le`), whereas at
   $n = 2$ the zonotope $Z_1$ is itself a segment (`cycleZonotope_two_eq_segment`). For all
   $2 \le n$, `cycleZonotopeGraphIsoTwicePuncturedHypercube` proves
   `cycleZonotopeGraph n ≃g twicePuncturedHypercubeGraph n`, transferring adjacency spectra and
   eigenspaces and specializing to the hexagon $Z_2$ ($n = 3$, $6$ vertices) and rhombic
   dodecahedron $Z_3$ ($n = 4$, $14$ vertices).

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Extreme points and $n = 1$ sharpness**: `cycleZonotope_one`, `extremePoints_cycleZonotope_one`,
  `isEmpty_twicePuncturedZModCube_one`, `zmodSupport`, `cycleVertexMap`,
  `cycleVertexMap_injective`, `cycleVertexFunctional`,
  `extremePoints_cycleZonotope_eq_range_cycleVertexMap`,
  `extremePoints_cycleZonotope_eq_singleton_maxFaces`, `eq_of_sum_cycleDiffVec_eq`.
- **1-skeleton isomorphism, spectral transfer, and specializations**:
  `twicePuncturedCubeEquivExtremePoints`, `card_extremePoints_cycleZonotope`,
  `cycleZonotopeGraph`, `segment_ne_cycleZonotope`, `cycleZonotopeGraph_adj_iff_of_three_le`,
  `cycleZonotope_two_eq_segment`, `cycleZonotopeGraph_adj_equiv_iff`,
  `cycleZonotopeGraphIsoTwicePuncturedHypercube`, `spectrumMultiset_cycleZonotopeGraph`,
  `cycleZonotopeGraphEigenspaceEquiv`, `card_extremePoints_hexagon`,
  `hexagonGraphIsoTwicePuncturedHypercube`, `card_extremePoints_rhombicDodecahedron`,
  `rhombicDodecahedronGraphIsoTwicePuncturedHypercube`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 1 (`\label{sec:intro}`, lines 126–130):
- Boundary complex of $Z_{n-1}$, 1-skeleton isomorphism with $\hat{\hat{Q}}_n$
  (`\cite[Cor.~3.7]{escobarmcwhirter}`), spectral identification, and hexagon $Z_2$ / rhombic
  dodecahedron $Z_3$ specializations: `cycleVertexMap`, `twicePuncturedCubeEquivExtremePoints`,
  `cycleZonotopeGraph`, `cycleZonotopeGraph_adj_iff_of_three_le`,
  `cycleZonotopeGraphIsoTwicePuncturedHypercube`, `spectrumMultiset_cycleZonotopeGraph`,
  `cycleZonotopeGraphEigenspaceEquiv`, `card_extremePoints_hexagon`,
  `hexagonGraphIsoTwicePuncturedHypercube`, `card_extremePoints_rhombicDodecahedron`,
  `rhombicDodecahedronGraphIsoTwicePuncturedHypercube`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Convex Finset Function Set SimpleGraph

/-! ### 1. Extreme Points, $n = 1$ Sharpness Contrast, and Bijection with $\hat{\hat{Q}}_n$ -/

section VerticesAndSharpness

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Sharpness witness at $n = 1$: `cycleDiffVec 1 0 = 0`, so `cycleZonotope 1 = {0}`. -/
@[simp]
theorem cycleZonotope_one : cycleZonotope 1 = ({0} : Set (Fin 1 → ℝ)) := by
  have hv : ∀ i : Fin 1, cycleDiffVec 1 i = 0 := fun i ↦ by
    ext j; fin_cases i; fin_cases j
    simp [cycleDiffVec_apply, Subsingleton.elim (cycleSucc (0 : Fin 1)) 0]
  ext x; simp only [mem_cycleZonotope_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, _, hx⟩ ↦ ?_, fun hx ↦ ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
  · rw [← hx]; simp [hv]
  · rw [hx]; simp [hv]

/-- At $n = 1$, `(cycleZonotope 1).extremePoints ℝ = {0}` has cardinality $1$. -/
theorem extremePoints_cycleZonotope_one :
    (cycleZonotope 1).extremePoints ℝ = ({0} : Set (Fin 1 → ℝ)) := by
  rw [cycleZonotope_one, extremePoints_singleton]

/-- Contrast at $n = 1$: `TwicePuncturedZModCube 1` is empty because every $u \in \mathbb{Z}_2^1$
equals either $\mathbb{0}_1$ or $\mathbb{1}_1$ (both of which map to $0 \in Z_0$). -/
theorem isEmpty_twicePuncturedZModCube_one : IsEmpty (TwicePuncturedZModCube 1) := by
  refine ⟨fun ⟨u, hu0, hu1⟩ ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one (u 0) with h0 | h1
  · exact hu0 (funext fun i ↦ by fin_cases i; exact h0)
  · exact hu1 (funext fun i ↦ by fin_cases i; exact h1)

/-- Support finset $\{i \in \mathrm{Fin}\, n : u_i = 1\}$ of $u \in \mathbb{Z}_2^n$. -/
def zmodSupport {n : ℕ} (u : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ u i = 1

theorem zmodSupport_def {n : ℕ} (u : Fin n → ZMod 2) :
    zmodSupport u = Finset.univ.filter fun i ↦ u i = 1 := rfl

@[simp, grind =]
theorem mem_zmodSupport_iff {n : ℕ} {u : Fin n → ZMod 2} {i : Fin n} :
    i ∈ zmodSupport u ↔ u i = 1 := by simp [zmodSupport_def]

private lemma not_mem_zmodSupport_iff {n : ℕ} {u : Fin n → ZMod 2} {i : Fin n} :
    i ∉ zmodSupport u ↔ u i = 0 := by
  rw [mem_zmodSupport_iff]; rcases zmod_two_eq_zero_or_one (u i) with h | h <;> simp [h]

@[simp]
theorem zmodSupport_eq_empty_iff {n : ℕ} {u : Fin n → ZMod 2} :
    zmodSupport u = ∅ ↔ u = zeroZModVertex n := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [not_mem_zmodSupport_iff, funext_iff, zeroZModVertex_apply]

@[simp]
theorem zmodSupport_eq_univ_iff {n : ℕ} {u : Fin n → ZMod 2} :
    zmodSupport u = Finset.univ ↔ u = allOnesZModVertex n := by
  rw [Finset.eq_univ_iff_forall]
  simp only [mem_zmodSupport_iff, funext_iff, allOnesZModVertex_apply]

private lemma zmodSupport_injective (n : ℕ) :
    Function.Injective (zmodSupport (n := n)) := by
  intro u v h; ext i
  have hi := Finset.ext_iff.mp h i; simp only [mem_zmodSupport_iff] at hi
  rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;> simp_all

/-- Generator subset-sum map $\Psi_n : \mathbb{Z}_2^n \setminus \{\mathbb{0}_n, \mathbb{1}_n\} \to
\mathbb{R}^n$, sending $u \mapsto \sum_{i : u_i = 1} v_i$. -/
def cycleVertexMap {n : ℕ} (u : TwicePuncturedZModCube n) : Fin n → ℝ :=
  ∑ i ∈ zmodSupport u.1, cycleDiffVec n i

theorem cycleVertexMap_def {n : ℕ} (u : TwicePuncturedZModCube n) :
    cycleVertexMap u = ∑ i ∈ zmodSupport u.1, cycleDiffVec n i := rfl

/-- Every `cycleVertexMap u` belongs to `subsetSums Finset.univ (cycleDiffVec n)`. -/
theorem cycleVertexMap_mem_subsetSums {n : ℕ} (u : TwicePuncturedZModCube n) :
    cycleVertexMap u ∈ subsetSums Finset.univ (cycleDiffVec n) :=
  ⟨zmodSupport u.1, Finset.subset_univ _, rfl⟩

/-- Every `cycleVertexMap u` belongs to `cycleZonotope n`. -/
theorem cycleVertexMap_mem_cycleZonotope {n : ℕ} (u : TwicePuncturedZModCube n) :
    cycleVertexMap u ∈ cycleZonotope n :=
  subsetSums_subset_zonotope Finset.univ (cycleDiffVec n) (cycleVertexMap_mem_subsetSums u)

/-- Nonemptiness of both `zmodSupport u.1` and `(zmodSupport u.1)ᶜ` for `u :
TwicePuncturedZModCube n`. -/
theorem zmodSupport_nonempty_and_compl_nonempty {n : ℕ} (u : TwicePuncturedZModCube n) :
    (zmodSupport u.1).Nonempty ∧ (zmodSupport u.1)ᶜ.Nonempty :=
  ⟨by rw [Finset.nonempty_iff_ne_empty, ne_eq, zmodSupport_eq_empty_iff]; exact u.2.1,
    by rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff,
      zmodSupport_eq_univ_iff]; exact u.2.2⟩

/-- Explicit linear functional exposing the singleton `{cycleVertexMap u}` inside
`cycleZonotope n`. -/
def cycleVertexFunctional {n : ℕ} (u : TwicePuncturedZModCube n) : Module.Dual ℝ (Fin n → ℝ) :=
  cycleSignFunctional (zmodSupport u.1) (zmodSupport u.1)ᶜ

theorem cycleVertexFunctional_def {n : ℕ} (u : TwicePuncturedZModCube n) :
    cycleVertexFunctional u = cycleSignFunctional (zmodSupport u.1) (zmodSupport u.1)ᶜ := rfl

/-- `cycleVertexFunctional u` exposes `{cycleVertexMap u}` as its maximizing face on
`cycleZonotope n`. -/
theorem zonotopeMaxFace_cycleVertexFunctional {n : ℕ} (u : TwicePuncturedZModCube n) :
    zonotopeMaxFace Finset.univ (cycleDiffVec n) (cycleVertexFunctional u) =
      {cycleVertexMap u} := by
  obtain ⟨hpos, hneg⟩ := zmodSupport_nonempty_and_compl_nonempty u
  have hdisj : Disjoint (zmodSupport u.1) (zmodSupport u.1)ᶜ := disjoint_compl_right
  have hunion : (zmodSupport u.1 ∪ (zmodSupport u.1)ᶜ)ᶜ = (∅ : Finset (Fin n)) := by simp
  rw [zonotopeMaxFace_eq_translate, cycleVertexFunctional_def,
    zonotopePosIndices_cycleSignFunctional hdisj hpos hneg,
    zonotopeZeroIndices_cycleSignFunctional hdisj hpos hneg, hunion, zonotope_empty,
    Set.image_singleton, zero_add, cycleVertexMap_def]

/-- Every `cycleVertexMap u` is an extreme point of `cycleZonotope n`. -/
theorem cycleVertexMap_mem_extremePoints {n : ℕ} (u : TwicePuncturedZModCube n) :
    cycleVertexMap u ∈ (cycleZonotope n).extremePoints ℝ := by
  have hexp : IsExposed ℝ (cycleZonotope n) {cycleVertexMap u} := by
    rw [← zonotopeMaxFace_cycleVertexFunctional u]
    exact isExposed_zonotopeMaxFace_cycleDiffVec (cycleVertexFunctional u)
  exact hexp.isExtreme.mem_extremePoints

/-- Uniqueness of proper subset sums: if $\sum_{i \in t_1} v_i = \sum_{i \in t_2} v_i$ and neither
$(t_1, t_2) = (\emptyset, \mathrm{univ})$ nor $(\mathrm{univ}, \emptyset)$, then $t_1 = t_2$. -/
theorem eq_of_sum_cycleDiffVec_eq {n : ℕ} {t₁ t₂ : Finset (Fin n)}
    (hsum : ∑ i ∈ t₁, cycleDiffVec n i = ∑ i ∈ t₂, cycleDiffVec n i)
    (h1 : ¬ (t₁ = ∅ ∧ t₂ = Finset.univ)) (h2 : ¬ (t₁ = Finset.univ ∧ t₂ = ∅)) :
    t₁ = t₂ := by
  rcases n with _ | m
  · exact Subsingleton.elim t₁ t₂
  · let d : Fin (m + 1) → ℝ := fun i ↦
      (if i ∈ t₁ then (1 : ℝ) else 0) - if i ∈ t₂ then 1 else 0
    have hd_sum : ∑ i : Fin (m + 1), d i • cycleDiffVec (m + 1) i = 0 := by
      simp_rw [d, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (· ∈ t₁) = t₁ := by ext i; simp
      have hf2 : Finset.univ.filter (· ∈ t₂) = t₂ := by ext i; simp
      rw [hf1, hf2, sub_eq_zero]; exact hsum
    have hd_const : ∀ i j : Fin (m + 1), d i = d j :=
      eq_of_sub_cyclePred_eq_zero fun j ↦ by
        rw [← sum_smul_cycleDiffVec_apply, hd_sum, Pi.zero_apply]
    set c : ℝ := d 0
    have hc_cases : c = 0 ∨ c = 1 ∨ c = -1 := by
      have h0 : d 0 = (if (0 : Fin (m + 1)) ∈ t₁ then 1 else 0) -
          if (0 : Fin (m + 1)) ∈ t₂ then 1 else 0 := rfl
      by_cases ha : (0 : Fin (m + 1)) ∈ t₁ <;> by_cases hb : (0 : Fin (m + 1)) ∈ t₂ <;>
        norm_num [c, h0, ha, hb]
    rcases hc_cases with hc0 | hc1 | hcm1
    · ext i
      have hi : d i = 0 := (hd_const i 0).trans hc0
      dsimp only [d] at hi
      by_cases ha : i ∈ t₁ <;> by_cases hb : i ∈ t₂ <;> simp only [ha, hb, ↓reduceIte] at hi ⊢ <;>
        linarith
    · exfalso
      refine h2 ⟨Finset.eq_univ_iff_forall.mpr fun i ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ ?_⟩
      · have hi : d i = 1 := (hd_const i 0).trans hc1
        dsimp only [d] at hi
        by_contra ha; by_cases hb : i ∈ t₂ <;> simp only [ha, hb, ↓reduceIte] at hi <;> linarith
      · have hi : d i = 1 := (hd_const i 0).trans hc1
        dsimp only [d] at hi
        intro hb; by_cases ha : i ∈ t₁ <;> simp only [ha, hb, ↓reduceIte] at hi <;> linarith
    · exfalso
      refine h1 ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ ?_,
        Finset.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
      · have hi : d i = -1 := (hd_const i 0).trans hcm1
        dsimp only [d] at hi
        intro ha; by_cases hb : i ∈ t₂ <;> simp only [ha, hb, ↓reduceIte] at hi <;> linarith
      · have hi : d i = -1 := (hd_const i 0).trans hcm1
        dsimp only [d] at hi
        by_contra hb; by_cases ha : i ∈ t₁ <;> simp only [ha, hb, ↓reduceIte] at hi <;> linarith

/-- `cycleVertexMap` is injective for every $n \in \mathbb{N}$. -/
theorem cycleVertexMap_injective (n : ℕ) :
    Function.Injective (cycleVertexMap (n := n)) := by
  intro u v h
  exact Subtype.ext <| zmodSupport_injective n <| eq_of_sum_cycleDiffVec_eq h
    (fun ⟨hu, _⟩ ↦ u.2.1 (zmodSupport_eq_empty_iff.mp hu))
    (fun ⟨hu, _⟩ ↦ u.2.2 (zmodSupport_eq_univ_iff.mp hu))

/-- For `2 ≤ n`, the origin `0` is NOT an extreme point of `cycleZonotope n`. -/
theorem zero_notMem_extremePoints_cycleZonotope {n : ℕ} (hn : 2 ≤ n) :
    (0 : Fin n → ℝ) ∉ (cycleZonotope n).extremePoints ℝ := by
  intro h0
  let i₀ : Fin n := ⟨0, by omega⟩
  have hv_mem : cycleDiffVec n i₀ ∈ cycleZonotope n := apply_mem_zonotope (Finset.mem_univ i₀)
  have hnv_mem : -cycleDiffVec n i₀ ∈ cycleZonotope n := neg_mem_cycleZonotope_iff.mpr hv_mem
  have hmid : (0 : Fin n → ℝ) ∈ openSegment ℝ (cycleDiffVec n i₀) (-cycleDiffVec n i₀) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_neg]⟩
  exact cycleDiffVec_ne_zero hn i₀ ((mem_extremePoints.mp h0).2 _ hv_mem _ hnv_mem hmid).1

/-- For `2 ≤ n`, `zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = {x}` iff `zonotopeZeroIndices`
is empty, both `zonotopePosIndices` and `zonotopeNegIndices` are nonempty, and `x` is the positive
generator sum. -/
theorem zonotopeMaxFace_cycleDiffVec_eq_singleton_iff {n : ℕ} (hn : 2 ≤ n)
    {φ : Module.Dual ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = {x} ↔
      zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ = ∅ ∧
        (zonotopePosIndices Finset.univ (cycleDiffVec n) φ).Nonempty ∧
        (zonotopeNegIndices Finset.univ (cycleDiffVec n) φ).Nonempty ∧
        ∑ i ∈ zonotopePosIndices Finset.univ (cycleDiffVec n) φ, cycleDiffVec n i = x := by
  refine ⟨fun hsing ↦ ?_, fun ⟨hz, _, _, hx⟩ ↦ ?_⟩
  · have hne : zonotopeMaxFace Finset.univ (cycleDiffVec n) φ ≠ cycleZonotope n := by
      intro heq; rw [heq] at hsing
      have hx0 : x = 0 := by
        have h0 : (0 : Fin n → ℝ) ∈ cycleZonotope n :=
          zero_mem_zonotope Finset.univ (cycleDiffVec n)
        rwa [hsing, Set.mem_singleton_iff, eq_comm] at h0
      subst hx0
      have hi₀ : cycleDiffVec n ⟨0, by omega⟩ ∈ cycleZonotope n :=
        apply_mem_zonotope (Finset.mem_univ _)
      rw [hsing, Set.mem_singleton_iff] at hi₀
      exact cycleDiffVec_ne_zero hn ⟨0, by omega⟩ hi₀
    obtain ⟨hpos_ne, hneg_ne⟩ :=
      zonotopePosIndices_cycleDiffVec_nonempty_and_neg_nonempty_of_exists_ne_zero
        (zonotopeMaxFace_cycleDiffVec_ne_iff.mp hne)
    have hsum_mem := sum_zonotopePosIndices_mem_zonotopeMaxFace Finset.univ (cycleDiffVec n) φ
    rw [hsing, Set.mem_singleton_iff] at hsum_mem
    have hz_empty : zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ = ∅ := by
      by_contra hz_ne
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hz_ne
      have hvj_mem : cycleDiffVec n j + x ∈ zonotopeMaxFace Finset.univ (cycleDiffVec n) φ := by
        rw [zonotopeMaxFace_eq_translate, hsum_mem]
        exact ⟨cycleDiffVec n j, apply_mem_zonotope hj, rfl⟩
      rw [hsing, Set.mem_singleton_iff, add_eq_right] at hvj_mem
      exact cycleDiffVec_ne_zero hn j hvj_mem
    exact ⟨hz_empty, hpos_ne, hneg_ne, hsum_mem⟩
  · rw [zonotopeMaxFace_eq_translate, hz, zonotope_empty, Set.image_singleton, zero_add, hx]

/-- **Vertex characterization (`2 ≤ n`)**: the extreme points of `cycleZonotope n` are precisely the
image of `cycleVertexMap` on `TwicePuncturedZModCube n`. -/
theorem extremePoints_cycleZonotope_eq_range_cycleVertexMap {n : ℕ} (hn : 2 ≤ n) :
    (cycleZonotope n).extremePoints ℝ = Set.range (cycleVertexMap (n := n)) := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨u, rfl⟩; exact cycleVertexMap_mem_extremePoints u)
  intro x hx
  have hx_sub : x ∈ subsetSums Finset.univ (cycleDiffVec n) := by
    have hsub := extremePoints_convexHull_subset (𝕜 := ℝ)
      (A := subsetSums Finset.univ (cycleDiffVec n))
    rw [← zonotope_eq_convexHull_subsetSums, ← cycleZonotope_def] at hsub
    exact hsub hx
  obtain ⟨t, -, rfl⟩ := hx_sub
  have ht_ne_empty : t ≠ ∅ := by
    rintro rfl; rw [Finset.sum_empty] at hx; exact zero_notMem_extremePoints_cycleZonotope hn hx
  have ht_ne_univ : t ≠ Finset.univ := by
    rintro rfl; rw [sum_cycleDiffVec] at hx; exact zero_notMem_extremePoints_cycleZonotope hn hx
  classical
  let u0 : Fin n → ZMod 2 := fun i ↦ if i ∈ t then 1 else 0
  have hu_supp : zmodSupport u0 = t := by ext i; by_cases hi : i ∈ t <;> simp [u0, hi]
  exact ⟨⟨u0, fun h ↦ ht_ne_empty (hu_supp ▸ zmodSupport_eq_empty_iff.mpr h),
      fun h ↦ ht_ne_univ (hu_supp ▸ zmodSupport_eq_univ_iff.mpr h)⟩,
    by rw [cycleVertexMap_def, hu_supp]⟩

/-- For `2 ≤ n`, the extreme points of `cycleZonotope n` coincide with the singleton maximizing
exposed faces `{x | ∃ φ, zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = {x}}`. -/
theorem extremePoints_cycleZonotope_eq_singleton_maxFaces {n : ℕ} (hn : 2 ≤ n) :
    (cycleZonotope n).extremePoints ℝ =
      {x : Fin n → ℝ |
        ∃ φ : Module.Dual ℝ (Fin n → ℝ),
          zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = {x}} := by
  ext x; constructor
  · intro hx; rw [extremePoints_cycleZonotope_eq_range_cycleVertexMap hn] at hx
    obtain ⟨u, rfl⟩ := hx; exact ⟨cycleVertexFunctional u, zonotopeMaxFace_cycleVertexFunctional u⟩
  · rintro ⟨φ, hφ⟩
    exact (hφ ▸ isExposed_zonotopeMaxFace_cycleDiffVec φ).isExtreme.mem_extremePoints

end VerticesAndSharpness

/-! ### 2. Boundary 1-Skeleton Isomorphism with $\hat{\hat{Q}}_n$ and Spectral Transfer -/

section SkeletonIsoAndSpectra

/-- **Canonical vertex bijection (`2 ≤ n`)**: `TwicePuncturedZModCube n`
($\mathbb{Z}_2^n \setminus \{\mathbb{0}_n, \mathbb{1}_n\}$) is in bijection with the extreme points
`(cycleZonotope n).extremePoints ℝ` via $u \mapsto \sum_{i : u_i = 1} v_i$. -/
noncomputable def twicePuncturedCubeEquivExtremePoints {n : ℕ} (hn : 2 ≤ n) :
    TwicePuncturedZModCube n ≃ (cycleZonotope n).extremePoints ℝ :=
  Equiv.ofBijective
    (fun u ↦ ⟨cycleVertexMap u, cycleVertexMap_mem_extremePoints u⟩)
    ⟨fun _ _ h ↦ cycleVertexMap_injective n (congrArg Subtype.val h), fun x ↦ by
      have hx : x.1 ∈ Set.range (cycleVertexMap (n := n)) :=
        (extremePoints_cycleZonotope_eq_range_cycleVertexMap hn).subset x.2
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, Subtype.ext hu⟩⟩

@[simp, grind =]
theorem twicePuncturedCubeEquivExtremePoints_apply_coe {n : ℕ} (hn : 2 ≤ n)
    (u : TwicePuncturedZModCube n) :
    (twicePuncturedCubeEquivExtremePoints hn u : Fin n → ℝ) = cycleVertexMap u := rfl

@[simp]
theorem cycleVertexMap_twicePuncturedCubeEquivExtremePoints_symm {n : ℕ} (hn : 2 ≤ n)
    (x : (cycleZonotope n).extremePoints ℝ) :
    cycleVertexMap ((twicePuncturedCubeEquivExtremePoints hn).symm x) = x.1 := by
  change (twicePuncturedCubeEquivExtremePoints hn
    ((twicePuncturedCubeEquivExtremePoints hn).symm x) : Fin n → ℝ) = x.1
  rw [(twicePuncturedCubeEquivExtremePoints hn).apply_symm_apply]

/-- Finiteness instance for `(cycleZonotope n).extremePoints ℝ`. -/
noncomputable instance instFintypeExtremePointsCycleZonotope (n : ℕ) :
    Fintype ((cycleZonotope n).extremePoints ℝ) := by
  rcases n with _ | _ | m
  · have heq : (cycleZonotope 0).extremePoints ℝ = ({0} : Set (Fin 0 → ℝ)) := by
      rw [Set.extremePoints_eq_self]; ext x
      exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦
        hx.symm ▸ zero_mem_zonotope Finset.univ (cycleDiffVec 0)⟩
    exact Fintype.ofEquiv ({0} : Set (Fin 0 → ℝ))
      { toFun := fun z ↦ ⟨z.1, heq.symm ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, heq ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · exact Fintype.ofEquiv ({0} : Set (Fin 1 → ℝ))
      { toFun := fun z ↦ ⟨z.1, extremePoints_cycleZonotope_one.symm ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, extremePoints_cycleZonotope_one ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · exact Fintype.ofEquiv (TwicePuncturedZModCube (m + 2))
      (twicePuncturedCubeEquivExtremePoints (by omega))

/-- For `2 ≤ n`, `cycleZonotope n` has `2 ^ n - 2` extreme points. -/
theorem card_extremePoints_cycleZonotope {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card ((cycleZonotope n).extremePoints ℝ) = 2 ^ n - 2 := by
  rw [← Fintype.card_congr (twicePuncturedCubeEquivExtremePoints hn),
    card_twicePuncturedZModCube (by omega)]

private lemma left_mem_extremePoints_segment {n : ℕ} {a b : Fin n → ℝ} (hab : a ≠ b) :
    a ∈ (segment ℝ a b).extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨left_mem_segment ℝ a b, fun x₁ hx₁ x₂ hx₂ ha_in ↦ ?_⟩
  rw [segment_eq_image'] at hx₁ hx₂
  obtain ⟨t₁, ⟨ht₁0, _⟩, rfl⟩ := hx₁; obtain ⟨t₂, ⟨ht₂0, _⟩, rfl⟩ := hx₂
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := ha_in
  have hlin : (α * t₁ + β * t₂) • (b - a) = 0 := by
    have h1 : α • (a + t₁ • (b - a)) + β • (a + t₂ • (b - a)) =
        (α + β) • a + (α * t₁ + β * t₂) • (b - a) := by
      rw [smul_add, smul_add, add_smul, add_smul, mul_smul, mul_smul]; abel
    rw [h1, hαβ, one_smul] at hcomb
    exact add_left_cancel (hcomb.trans (add_zero a).symm)
  have hcoef : α * t₁ + β * t₂ = 0 :=
    (smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hab.symm)
  have hmul1 : α * t₁ = 0 :=
    le_antisymm (by linarith [mul_nonneg hβ ht₂0]) (mul_nonneg hα ht₁0)
  have hmul2 : β * t₂ = 0 :=
    le_antisymm (by linarith [mul_nonneg hα ht₁0]) (mul_nonneg hβ ht₂0)
  rcases mul_eq_zero.mp hmul1 with hα0 | ht₁_0
  · have ht₂_0 : t₂ = 0 := (mul_eq_zero.mp hmul2).resolve_left (by linarith)
    exact Or.inr (by simp [ht₂_0])
  · exact Or.inl (by simp [ht₁_0])

private lemma segment_eq_segment_iff {n : ℕ} {a b c d : Fin n → ℝ} (hab : a ≠ b) :
    segment ℝ a b = segment ℝ c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have ha_ext : a ∈ (segment ℝ c d).extremePoints ℝ :=
      heq ▸ left_mem_extremePoints_segment hab
    have hb_ext : b ∈ (segment ℝ c d).extremePoints ℝ :=
      ((segment_symm ℝ b a).trans heq) ▸ left_mem_extremePoints_segment hab.symm
    have hsub_cd : (segment ℝ c d).extremePoints ℝ ⊆ ({c, d} : Set (Fin n → ℝ)) := by
      rw [← convexHull_pair]; exact extremePoints_convexHull_subset
    rcases hsub_cd ha_ext with rfl | hac <;> rcases hsub_cd hb_ext with rfl | hbd
    · exact (hab rfl).elim
    · rw [Set.mem_singleton_iff] at hbd; exact Or.inl ⟨rfl, hbd⟩
    · rw [Set.mem_singleton_iff] at hac; exact Or.inr ⟨hac, rfl⟩
    · rw [Set.mem_singleton_iff] at hac hbd; exact (hab (hac.trans hbd.symm)).elim
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_symm ℝ _ _

/-- **Boundary 1-skeleton of the cycle zonotope $Z_{n-1}$**: two distinct extreme points `x ≠ y` of
`cycleZonotope n` are adjacent iff `segment ℝ x.1 y.1` is a **proper** maximizing exposed face
(`segment ℝ x.1 y.1 ≠ cycleZonotope n`), i.e. a 1-dimensional face in the boundary complex of
$Z_{n-1}$. For $3 \le n$, $\dim Z_{n-1} = n - 1 \ge 2$, so every segment face is automatically
proper (`cycleZonotopeGraph_adj_iff_of_three_le`). -/
def cycleZonotopeGraph (n : ℕ) : SimpleGraph ((cycleZonotope n).extremePoints ℝ) where
  Adj x y := x ≠ y ∧ segment ℝ x.1 y.1 ≠ cycleZonotope n ∧
    ∃ φ : Module.Dual ℝ (Fin n → ℝ),
      zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ x.1 y.1
  symm := ⟨fun x y ⟨hne, hprop, φ, hφ⟩ ↦
    ⟨hne.symm, segment_symm ℝ y.1 x.1 ▸ hprop, φ, hφ.trans (segment_symm ℝ x.1 y.1)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem cycleZonotopeGraph_def (n : ℕ) :
    (cycleZonotopeGraph n).Adj = fun x y ↦
      x ≠ y ∧ segment ℝ x.1 y.1 ≠ cycleZonotope n ∧
        ∃ φ : Module.Dual ℝ (Fin n → ℝ),
          zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ x.1 y.1 := rfl

@[simp, grind =]
theorem cycleZonotopeGraph_adj_iff {n : ℕ} {x y : (cycleZonotope n).extremePoints ℝ} :
    (cycleZonotopeGraph n).Adj x y ↔
      x ≠ y ∧ segment ℝ x.1 y.1 ≠ cycleZonotope n ∧
        ∃ φ : Module.Dual ℝ (Fin n → ℝ),
          zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ x.1 y.1 := Iff.rfl

/-- For `3 ≤ n`, no line segment `segment ℝ a b` can equal `cycleZonotope n` because
`cycleZonotope n` has `2 ^ n - 2 ≥ 6 > 2` extreme points while a segment has at most `2`. -/
theorem segment_ne_cycleZonotope {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℝ) :
    segment ℝ a b ≠ cycleZonotope n := by
  intro heq; classical
  have hsub : (cycleZonotope n).extremePoints ℝ ⊆ ({a, b} : Finset (Fin n → ℝ)) := by
    rw [← heq, Finset.coe_insert, Finset.coe_singleton, ← convexHull_pair]
    exact extremePoints_convexHull_subset
  have hle : Fintype.card ((cycleZonotope n).extremePoints ℝ) ≤ 2 :=
    (Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ hsub)).trans
      (by simpa using Finset.card_insert_le a {b})
  rw [card_extremePoints_cycleZonotope (by omega)] at hle
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hpow : 8 ≤ 2 ^ (k + 3) := by
    calc 8 = 1 * 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k * 2 ^ 3 := Nat.mul_le_mul_right _ (Nat.one_le_pow k 2 (by omega))
      _ = 2 ^ (k + 3) := (pow_add 2 k 3).symm
  omega

/-- For `3 ≤ n`, every maximizing segment face is automatically proper, so `cycleZonotopeGraph n`
adjacency reduces to `x ≠ y ∧ ∃ φ, zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ x y`.
-/
theorem cycleZonotopeGraph_adj_iff_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {x y : (cycleZonotope n).extremePoints ℝ} :
    (cycleZonotopeGraph n).Adj x y ↔
      x ≠ y ∧ ∃ φ : Module.Dual ℝ (Fin n → ℝ),
        zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ x.1 y.1 := by
  simp [segment_ne_cycleZonotope hn x.1 y.1]

/-- Sharpness at $n = 2$: $Z_1 = \mathrm{cycleZonotope}\, 2$ equals the closed segment between
$v_1 = (-1, 1)$ and $v_0 = (1, -1)$ (explaining why the improper face $\varphi = 0$ is itself a
segment at $n = 2$, whereas the boundary complex of $Z_1$ is 0-dimensional and edgeless like
$\hat{\hat{Q}}_2$). -/
theorem cycleZonotope_two_eq_segment :
    cycleZonotope 2 = segment ℝ (cycleDiffVec 2 1) (cycleDiffVec 2 0) := by
  have hv1 : cycleDiffVec 2 1 = -cycleDiffVec 2 0 := by
    have hsum := sum_cycleDiffVec 2
    rw [Fin.sum_univ_two, add_eq_zero_iff_neg_eq] at hsum; exact hsum.symm
  ext x; rw [mem_cycleZonotope_iff, segment_eq_image']
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Fin.sum_univ_two, hv1, smul_neg]
    refine ⟨(c 0 + (1 - c 1)) / 2, ?_, ?_⟩
    · obtain ⟨hc00, hc01⟩ := hc 0; obtain ⟨hc10, hc11⟩ := hc 1
      exact ⟨by linarith, by linarith⟩
    · dsimp only
      rw [sub_neg_eq_add, ← two_smul ℝ (cycleDiffVec 2 0), smul_smul]
      have hmul : (c 0 + (1 - c 1)) / 2 * 2 = c 0 + (1 - c 1) := by ring
      rw [hmul, add_smul, sub_smul, one_smul]; abel
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rw [hv1, sub_neg_eq_add, ← two_smul ℝ (cycleDiffVec 2 0), smul_smul]
    by_cases hthalf : t ≤ 1 / 2
    · refine ⟨fun i ↦ if i = 0 then 0 else 1 - 2 * t, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> dsimp only <;> split_ifs <;> constructor <;> linarith
      · rw [Fin.sum_univ_two, hv1]
        simp only [Fin.isValue, ↓reduceIte, zero_smul, zero_add,
          show (1 : Fin 2) ≠ 0 by decide, smul_neg, sub_smul, one_smul, mul_comm t 2]
        abel
    · refine ⟨fun i ↦ if i = 0 then 2 * t - 1 else 0, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> dsimp only <;> split_ifs <;> constructor <;> linarith
      · rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, zero_smul, add_zero,
          sub_smul, one_smul, mul_comm t 2]
        abel

private lemma translate_zonotope_singleton {n : ℕ} (j : Fin n) (p : Fin n → ℝ) :
    (fun x ↦ x + p) '' zonotope {j} (cycleDiffVec n) =
      segment ℝ p (p + cycleDiffVec n j) := by
  rw [zonotope_singleton]
  have hfun : (fun x : Fin n → ℝ ↦ x + p) = ⇑(AffineEquiv.vaddConst ℝ p).toAffineMap := by
    ext x; simp [add_comm]
  rw [hfun, image_segment]; simp [add_comm]

private lemma card_zonotopeZeroIndices_le_one_of_eq_segment {n : ℕ}
    {φ : Module.Dual ℝ (Fin n → ℝ)} {a b : Fin n → ℝ}
    (hseg : zonotopeMaxFace Finset.univ (cycleDiffVec n) φ = segment ℝ a b)
    (hne_face : zonotopeMaxFace Finset.univ (cycleDiffVec n) φ ≠ cycleZonotope n) :
    (zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ).card ≤ 1 := by
  by_contra hgt; push Not at hgt
  set Z0 := zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ
  set P := ∑ i ∈ zonotopePosIndices Finset.univ (cycleDiffVec n) φ, cycleDiffVec n i
  have hli : LinearIndependent ℝ (fun i : Z0 ↦ cycleDiffVec n i.1) :=
    linearIndependent_cycleDiffVec_subtype
      (zonotopeZeroIndices_cycleDiffVec_ne_univ_of_exists_ne_zero
        (zonotopeMaxFace_cycleDiffVec_ne_iff.mp hne_face))
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hgt
  have hmem_face : ∀ z ∈ zonotope Z0 (cycleDiffVec n), z + P ∈ segment ℝ a b := fun z hz ↦ by
    rw [← hseg, zonotopeMaxFace_eq_translate]; exact ⟨z, hz, rfl⟩
  have hP_mem : P ∈ segment ℝ a b := by
    simpa using hmem_face 0 (zero_mem_zonotope Z0 (cycleDiffVec n))
  have hv₁_mem : cycleDiffVec n j₁ + P ∈ segment ℝ a b := hmem_face _ (apply_mem_zonotope hj₁)
  have hv₂_mem : cycleDiffVec n j₂ + P ∈ segment ℝ a b := hmem_face _ (apply_mem_zonotope hj₂)
  rw [segment_eq_image'] at hP_mem hv₁_mem hv₂_mem
  obtain ⟨t₀, -, ht₀⟩ := hP_mem; obtain ⟨t₁, -, ht₁⟩ := hv₁_mem; obtain ⟨t₂, -, ht₂⟩ := hv₂_mem
  have hd₁ : cycleDiffVec n j₁ = (t₁ - t₀) • (b - a) := by
    calc cycleDiffVec n j₁ = (cycleDiffVec n j₁ + P) - P := by abel
      _ = (a + t₁ • (b - a)) - (a + t₀ • (b - a)) := by rw [← ht₁, ← ht₀]
      _ = (t₁ - t₀) • (b - a) := by rw [sub_smul]; abel
  have hd₂ : cycleDiffVec n j₂ = (t₂ - t₀) • (b - a) := by
    calc cycleDiffVec n j₂ = (cycleDiffVec n j₂ + P) - P := by abel
      _ = (a + t₂ • (b - a)) - (a + t₀ • (b - a)) := by rw [← ht₂, ← ht₀]
      _ = (t₂ - t₀) • (b - a) := by rw [sub_smul]; abel
  have hrel : (t₂ - t₀) • cycleDiffVec n j₁ - (t₁ - t₀) • cycleDiffVec n j₂ = 0 := by
    rw [hd₁, hd₂, smul_smul, smul_smul, mul_comm (t₂ - t₀), sub_self]
  classical
  let c : Z0 → ℝ := fun i ↦
    if i.1 = j₁ then t₂ - t₀ else if i.1 = j₂ then -(t₁ - t₀) else 0
  let u₁ : Z0 := ⟨j₁, hj₁⟩
  let u₂ : Z0 := ⟨j₂, hj₂⟩
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hj₁₂ (congrArg Subtype.val h)
  have hcsum : ∑ i : Z0, c i • cycleDiffVec n i.1 = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset Z0))]
    · rw [Finset.sum_pair hu₁₂]
      simp only [u₁, u₂, c, ↓reduceIte, Ne.symm hj₁₂, neg_smul, ← sub_eq_add_neg]
      exact hrel
    · intro i _ hi_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
      have hi1 : i.1 ≠ j₁ := fun h ↦ hi_not.1 (Subtype.ext h)
      have hi2 : i.1 ≠ j₂ := fun h ↦ hi_not.2 (Subtype.ext h)
      simp [c, hi1, hi2]
  have hc₂ : c u₂ = 0 := Fintype.linearIndependent_iff.mp hli c hcsum u₂
  have hc₂_eval : c u₂ = -(t₁ - t₀) := by simp [u₂, c, Ne.symm hj₁₂]
  have ht₁₀ : t₁ - t₀ = 0 := neg_eq_zero.mp (hc₂_eval.symm.trans hc₂)
  rw [ht₁₀, zero_smul] at hd₁
  have hn2 : 2 ≤ n := by have hcard := Finset.card_le_univ Z0; rw [Fintype.card_fin] at hcard; omega
  exact cycleDiffVec_ne_zero hn2 j₁ hd₁

private lemma zmodSupport_add_single_of_notMem {n : ℕ} {u : Fin n → ZMod 2} {j : Fin n}
    (hj : j ∉ zmodSupport u) :
    zmodSupport (u + Pi.single j 1) = insert j (zmodSupport u) := by
  have huj : u j = 0 := not_mem_zmodSupport_iff.mp hj
  ext i; rw [mem_zmodSupport_iff, Finset.mem_insert, mem_zmodSupport_iff, Pi.add_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [huj]
  · simp [hij]

/-- Adjacency equivalence along `twicePuncturedCubeEquivExtremePoints`: for all `2 ≤ n` and
`u, v : TwicePuncturedZModCube n`, `cycleZonotopeGraph n` adjacency holds if and only if `u` and
`v` are adjacent in `twicePuncturedHypercubeGraph n`. -/
theorem cycleZonotopeGraph_adj_equiv_iff {n : ℕ} (hn : 2 ≤ n)
    (u v : TwicePuncturedZModCube n) :
    (cycleZonotopeGraph n).Adj
        (twicePuncturedCubeEquivExtremePoints hn u)
        (twicePuncturedCubeEquivExtremePoints hn v) ↔
      (twicePuncturedHypercubeGraph n).Adj u v := by
  rw [cycleZonotopeGraph_adj_iff, twicePuncturedHypercubeGraph_adj_iff,
    ← zmodHypercubeGraph_adj_iff_hammingDist, zmodHypercubeGraph_adj_iff_exists_add_single]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, twicePuncturedCubeEquivExtremePoints_apply_coe]
  constructor
  · rintro ⟨huv, hprop, φ, hφ⟩
    have hxy_ne : cycleVertexMap u ≠ cycleVertexMap v := (cycleVertexMap_injective n).ne huv
    have hne_face : zonotopeMaxFace Finset.univ (cycleDiffVec n) φ ≠ cycleZonotope n := hφ ▸ hprop
    obtain ⟨hpos_ne, hneg_ne⟩ :=
      zonotopePosIndices_cycleDiffVec_nonempty_and_neg_nonempty_of_exists_ne_zero
        (zonotopeMaxFace_cycleDiffVec_ne_iff.mp hne_face)
    have hcard_le := card_zonotopeZeroIndices_le_one_of_eq_segment hφ hne_face
    have hcard_ne_zero : (zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ).card ≠ 0 := by
      intro h0; rw [Finset.card_eq_zero] at h0
      rw [zonotopeMaxFace_eq_translate, h0, zonotope_empty, Set.image_singleton, zero_add] at hφ
      have hu_mem : cycleVertexMap u ∈ segment ℝ (cycleVertexMap u) (cycleVertexMap v) :=
        left_mem_segment ℝ _ _
      have hv_mem : cycleVertexMap v ∈ segment ℝ (cycleVertexMap u) (cycleVertexMap v) :=
        right_mem_segment ℝ _ _
      rw [← hφ, Set.mem_singleton_iff] at hu_mem hv_mem
      exact hxy_ne (hu_mem.trans hv_mem.symm)
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (by omega :
      (zonotopeZeroIndices Finset.univ (cycleDiffVec n) φ).card = 1)
    set Ipos := zonotopePosIndices Finset.univ (cycleDiffVec n) φ
    have hj_not_pos : j ∉ Ipos := by
      have hdisj := disjoint_zonotopeZeroIndices_zonotopePosIndices Finset.univ (cycleDiffVec n) φ
      rwa [hj_eq, Finset.disjoint_singleton_left] at hdisj
    let p : Fin n → ℝ := ∑ i ∈ Ipos, cycleDiffVec n i
    have hseg_eq : segment ℝ (cycleVertexMap u) (cycleVertexMap v) =
        segment ℝ p (p + cycleDiffVec n j) := by
      rw [← hφ, zonotopeMaxFace_eq_translate, hj_eq, translate_zonotope_singleton]
    have hp_ins : p + cycleDiffVec n j = ∑ i ∈ insert j Ipos, cycleDiffVec n i := by
      rw [Finset.sum_insert hj_not_pos, add_comm]
    rcases (segment_eq_segment_iff hxy_ne).mp hseg_eq with ⟨hu_p, hv_pj⟩ | ⟨hu_pj, hv_p⟩
    · rw [hp_ins] at hv_pj
      have hsupp_u : zmodSupport u.1 = Ipos :=
        eq_of_sum_cycleDiffVec_eq hu_p
          (fun ⟨h, _⟩ ↦ u.2.1 (zmodSupport_eq_empty_iff.mp h))
          (fun ⟨h, _⟩ ↦ u.2.2 (zmodSupport_eq_univ_iff.mp h))
      have hsupp_v : zmodSupport v.1 = insert j Ipos :=
        eq_of_sum_cycleDiffVec_eq hv_pj
          (fun ⟨h, _⟩ ↦ v.2.1 (zmodSupport_eq_empty_iff.mp h))
          (fun ⟨h, _⟩ ↦ v.2.2 (zmodSupport_eq_univ_iff.mp h))
      refine ⟨j, zmodSupport_injective n ?_⟩
      rw [hsupp_v, zmodSupport_add_single_of_notMem (hsupp_u ▸ hj_not_pos), hsupp_u]
    · rw [hp_ins] at hu_pj
      have hsupp_v : zmodSupport v.1 = Ipos :=
        eq_of_sum_cycleDiffVec_eq hv_p
          (fun ⟨h, _⟩ ↦ v.2.1 (zmodSupport_eq_empty_iff.mp h))
          (fun ⟨h, _⟩ ↦ v.2.2 (zmodSupport_eq_univ_iff.mp h))
      have hsupp_u : zmodSupport u.1 = insert j Ipos :=
        eq_of_sum_cycleDiffVec_eq hu_pj
          (fun ⟨h, _⟩ ↦ u.2.1 (zmodSupport_eq_empty_iff.mp h))
          (fun ⟨h, _⟩ ↦ u.2.2 (zmodSupport_eq_univ_iff.mp h))
      have hvj : u.1 = v.1 + Pi.single j 1 := zmodSupport_injective n <| by
        rw [hsupp_u, zmodSupport_add_single_of_notMem (hsupp_v ▸ hj_not_pos), hsupp_v]
      refine ⟨j, funext fun i ↦ ?_⟩
      rw [hvj, Pi.add_apply, Pi.add_apply, add_assoc]
      rcases eq_or_ne i j with rfl | hij
      · simp [show (1 : ZMod 2) + 1 = 0 from rfl]
      · simp [Pi.single_eq_of_ne hij]
  · rintro ⟨j, hv_eq⟩
    have huv : u ≠ v := by
      intro heq
      have h1 := congrFun hv_eq j
      rw [congrArg Subtype.val heq, Pi.add_apply, Pi.single_eq_same] at h1
      rcases zmod_two_eq_zero_or_one (v.1 j) with h0 | h1'
      · rw [h0] at h1; exact nomatch h1
      · rw [h1'] at h1; exact nomatch h1
    have hex : ∀ (a b : TwicePuncturedZModCube n),
        b.1 = a.1 + Pi.single j 1 → a.1 j = 0 →
        segment ℝ (cycleVertexMap a) (cycleVertexMap b) ≠ cycleZonotope n ∧
          ∃ φ : Module.Dual ℝ (Fin n → ℝ),
            zonotopeMaxFace Finset.univ (cycleDiffVec n) φ =
              segment ℝ (cycleVertexMap a) (cycleVertexMap b) := by
      intro a b hba haj0
      have hj_not_a : j ∉ zmodSupport a.1 := not_mem_zmodSupport_iff.mpr haj0
      have hsupp_b : zmodSupport b.1 = insert j (zmodSupport a.1) := by
        rw [hba, zmodSupport_add_single_of_notMem hj_not_a]
      let Ipos := zmodSupport a.1
      let Ineg := (insert j Ipos)ᶜ
      have hpos : Ipos.Nonempty := (zmodSupport_nonempty_and_compl_nonempty a).1
      have hneg : Ineg.Nonempty := by
        change (insert j (zmodSupport a.1))ᶜ.Nonempty
        rw [← hsupp_b]
        exact (zmodSupport_nonempty_and_compl_nonempty b).2
      have hdisj : Disjoint Ipos Ineg :=
        Disjoint.mono_left (Finset.subset_insert j Ipos) disjoint_compl_right
      let φ := cycleSignFunctional Ipos Ineg
      have hunion_compl : (Ipos ∪ Ineg)ᶜ = ({j} : Finset (Fin n)) := by
        ext i; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, Ineg,
          Finset.mem_insert]
        by_cases hij : i = j <;> by_cases hia : i ∈ Ipos
        · subst hij; exact absurd hia hj_not_a
        · subst hij; simp [hia]
        · simp [hij, hia]
        · simp [hij, hia]
      have hface : zonotopeMaxFace Finset.univ (cycleDiffVec n) φ =
          segment ℝ (cycleVertexMap a) (cycleVertexMap b) := by
        rw [zonotopeMaxFace_eq_translate,
          zonotopePosIndices_cycleSignFunctional hdisj hpos hneg,
          zonotopeZeroIndices_cycleSignFunctional hdisj hpos hneg,
          hunion_compl, translate_zonotope_singleton]
        have hb_eq : cycleVertexMap b = cycleVertexMap a + cycleDiffVec n j := by
          rw [cycleVertexMap_def, cycleVertexMap_def, hsupp_b,
            Finset.sum_insert hj_not_a, add_comm]
        rw [hb_eq]; rfl
      have hne_z : segment ℝ (cycleVertexMap a) (cycleVertexMap b) ≠ cycleZonotope n := by
        rw [← hface, zonotopeMaxFace_cycleDiffVec_ne_iff]
        have hpos_mem : hpos.choose ∈ zonotopePosIndices Finset.univ (cycleDiffVec n) φ := by
          rw [zonotopePosIndices_cycleSignFunctional hdisj hpos hneg]
          exact hpos.choose_spec
        exact ⟨hpos.choose, (mem_zonotopePosIndices_iff.mp hpos_mem).2.ne'⟩
      exact ⟨hne_z, φ, hface⟩
    rcases zmod_two_eq_zero_or_one (u.1 j) with huj0 | huj1
    · obtain ⟨hne_z, φ, hφ⟩ := hex u v hv_eq huj0
      exact ⟨huv, hne_z, φ, hφ⟩
    · have hvj0 : v.1 j = 0 := by rw [hv_eq, Pi.add_apply, huj1, Pi.single_eq_same]; rfl
      have hu_eq : u.1 = v.1 + Pi.single j 1 := by
        ext i; rw [hv_eq, Pi.add_apply, Pi.add_apply, add_assoc]
        rcases eq_or_ne i j with rfl | hij
        · simp [show (1 : ZMod 2) + 1 = 0 from rfl]
        · simp [Pi.single_eq_of_ne hij]
      obtain ⟨hne_z, φ, hφ⟩ := hex v u hu_eq hvj0
      exact ⟨huv, segment_symm ℝ (cycleVertexMap v) (cycleVertexMap u) ▸ hne_z,
        φ, hφ.trans (segment_symm ℝ _ _)⟩

/-- **Escobar–McWhirter 1-skeleton isomorphism (`2 ≤ n`)**: `cycleZonotopeGraph n` is canonically
isomorphic to `twicePuncturedHypercubeGraph n` ($\hat{\hat{Q}}_n$). -/
noncomputable def cycleZonotopeGraphIsoTwicePuncturedHypercube {n : ℕ} (hn : 2 ≤ n) :
    cycleZonotopeGraph n ≃g twicePuncturedHypercubeGraph n where
  toEquiv := (twicePuncturedCubeEquivExtremePoints hn).symm
  map_rel_iff' {x y} := by
    let u := (twicePuncturedCubeEquivExtremePoints hn).symm x
    let v := (twicePuncturedCubeEquivExtremePoints hn).symm y
    have hx : x = twicePuncturedCubeEquivExtremePoints hn u :=
      ((twicePuncturedCubeEquivExtremePoints hn).apply_symm_apply x).symm
    have hy : y = twicePuncturedCubeEquivExtremePoints hn v :=
      ((twicePuncturedCubeEquivExtremePoints hn).apply_symm_apply y).symm
    conv_rhs => rw [hx, hy]
    exact (cycleZonotopeGraph_adj_equiv_iff hn u v).symm

@[simp, grind =]
theorem cycleZonotopeGraphIsoTwicePuncturedHypercube_apply {n : ℕ} (hn : 2 ≤ n)
    (x : (cycleZonotope n).extremePoints ℝ) :
    cycleZonotopeGraphIsoTwicePuncturedHypercube hn x =
      (twicePuncturedCubeEquivExtremePoints hn).symm x := rfl

@[simp, grind =]
theorem cycleZonotopeGraphIsoTwicePuncturedHypercube_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (u : TwicePuncturedZModCube n) :
    (cycleZonotopeGraphIsoTwicePuncturedHypercube hn).symm u =
      twicePuncturedCubeEquivExtremePoints hn u := rfl

/-- Decidable adjacency instance for `cycleZonotopeGraph n`. -/
noncomputable instance instDecidableRelCycleZonotopeGraphAdj (n : ℕ) :
    DecidableRel (cycleZonotopeGraph n).Adj := by
  classical infer_instance

/-- **Adjacency spectrum of `cycleZonotopeGraph n` (`2 ≤ n`)**: coincides with the adjacency
spectrum of `twicePuncturedHypercubeGraph n`. -/
theorem spectrumMultiset_cycleZonotopeGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleZonotopeGraph n).spectrumMultiset =
      (twicePuncturedHypercubeGraph n).spectrumMultiset :=
  (cycleZonotopeGraphIsoTwicePuncturedHypercube hn).spectrumMultiset_eq

/-- **Eigenspace equivalence for `cycleZonotopeGraph n` (`2 ≤ n`)**: for every $\theta \in
\mathbb{R}$, `(cycleZonotopeGraph n).eigenspace θ` is linearly isomorphic to
`(twicePuncturedHypercubeGraph n).eigenspace θ`. -/
noncomputable def cycleZonotopeGraphEigenspaceEquiv {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    (cycleZonotopeGraph n).eigenspace θ ≃ₗ[ℝ]
      (twicePuncturedHypercubeGraph n).eigenspace θ :=
  (cycleZonotopeGraphIsoTwicePuncturedHypercube hn).eigenspaceLinearEquiv θ

/-! ### 3. Concrete Specializations: Hexagon $Z_2$ ($n = 3$) and Rhombic Dodecahedron $Z_3$
($n = 4$) -/

/-- The hexagon $Z_2$ (`cycleZonotope 3`) has $6$ extreme points. -/
theorem card_extremePoints_hexagon :
    Fintype.card ((cycleZonotope 3).extremePoints ℝ) = 6 := by
  rw [card_extremePoints_cycleZonotope (by omega)]; norm_num

/-- Graph isomorphism between the 1-skeleton of the hexagon $Z_2$ (`cycleZonotopeGraph 3`) and the
twice-punctured 3-cube $\hat{\hat{Q}}_3$ (`twicePuncturedHypercubeGraph 3`). -/
noncomputable def hexagonGraphIsoTwicePuncturedHypercube :
    cycleZonotopeGraph 3 ≃g twicePuncturedHypercubeGraph 3 :=
  cycleZonotopeGraphIsoTwicePuncturedHypercube (by omega)

/-- The rhombic dodecahedron $Z_3$ (`cycleZonotope 4`) has $14$ extreme points. -/
theorem card_extremePoints_rhombicDodecahedron :
    Fintype.card ((cycleZonotope 4).extremePoints ℝ) = 14 := by
  rw [card_extremePoints_cycleZonotope (by omega)]; norm_num

/-- Graph isomorphism between the 1-skeleton of the rhombic dodecahedron $Z_3$
(`cycleZonotopeGraph 4`) and the twice-punctured 4-cube $\hat{\hat{Q}}_4$
(`twicePuncturedHypercubeGraph 4`). -/
noncomputable def rhombicDodecahedronGraphIsoTwicePuncturedHypercube :
    cycleZonotopeGraph 4 ≃g twicePuncturedHypercubeGraph 4 :=
  cycleZonotopeGraphIsoTwicePuncturedHypercube (by omega)

end SkeletonIsoAndSpectra

end Papers.arxiv_2608_27887
