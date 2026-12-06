module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Digit Tiles and Self-Similar Lebesgue Measures on the Complex Plane

This module establishes the measure-theoretic and fractal-tiling foundations for equal-contraction
iterated function systems and plane-filling self-similar digit tiles on $\mathbb{C}$:
1. **Planar Lebesgue and Hausdorff measure identification and similarity scaling**:
   identifies two-dimensional Euclidean Hausdorff measure `μHE[2]` with `volume` on $\mathbb{C}$,
   relates `volume` to raw Hausdorff measure `μH[2]` by the factor $\pi / 4$, proves that normalized
   restricted Lebesgue and Hausdorff measures coincide on every subset of $\mathbb{C}$, and derives
   exact area scaling for orientation-preserving and orientation-reversing similarities on
   $\mathbb{C}$.
2. **Hutchinson's theorem at similarity dimension $2$**: proves that for an equal-contraction IFS of
   $N = |\iota|$ similarities or anti-similarities on $\mathbb{C}$ with area scaling $1 / N$, any
   compact invariant set $K = \bigcup_{i \in \iota} f_i(K)$ of positive Lebesgue measure has
   measure-zero pairwise overlaps $\mathrm{vol}(f_i(K) \cap f_j(K)) = 0$ ($i \ne j$), and its
   normalized Lebesgue probability measure $(\mathrm{vol}\,K)^{-1} \cdot \mathrm{vol}|_K$ satisfies
   the equal-weight self-similar fixed-point equation
   $\nu = \sum_{i \in \iota} N^{-1} \cdot \nu.\mathrm{map}(f_i)$.
3. **Bandt / Lagarias–Wang plane-filling self-similar digit tiles**: defines complete residue system
   digit data `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over discrete cobounded subrings $L
   \subseteq
   \mathbb{C}$, proves level-$k$ radix completeness, full-plane lattice covering
   $\bigcup_{q \in L} (K + q) = \mathbb{C}$, positive Lebesgue area, nonempty interior (via the
   Baire category theorem), and the Open Set Condition (`Dynamics.SatisfiesOSC`), together with
   conjugacy invariance under uniform digit shifts $t_i = d_i - c$.
4. **Canonical arithmetic instantiations**: instantiates
   `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` for
   quadratic root rings $\mathbb{Z}[\lambda_{N, \ell}]$ ($\lambda^2 - \ell \lambda + N = 0$,
   $\ell^2 < 4 N$, standard digits $\{0, \dots, N - 1\}$) and for Gaussian integer rings
   $\mathbb{Z}[i]$ (`Papers.arxiv_2604_05010.gaussSubring`, both for primitive bases $\gcd(|p|,
   |q|) = 1$ and for
   $\lambda = 2$).

## Main declarations

- `Papers.arxiv_2604_05010.euclideanHausdorffMeasure_two_complex`,
  `Papers.arxiv_2604_05010.volume_complex_eq_smul_hausdorffMeasure_two`,
  `Papers.arxiv_2604_05010.normalizedVolume_eq_normalizedHausdorffMeasure_two`: planar Lebesgue
  and Hausdorff
  measure identifications.
- `Papers.arxiv_2604_05010.volume_preimage_mul_complex`,
  `Papers.arxiv_2604_05010.volume_image_mul_complex`,
  `Papers.arxiv_2604_05010.volume_preimage_complexSimilarity`,
  `Papers.arxiv_2604_05010.volume_image_complexSimilarity`,
  `Papers.arxiv_2604_05010.volume_preimage_complexAntiSimilarity`,
  `Papers.arxiv_2604_05010.volume_image_complexAntiSimilarity`:
  area scaling under similarities and anti-similarities on $\mathbb{C}$.
- `Papers.arxiv_2604_05010.volume_inter_image_eq_zero_of_selfSimilar`,
  `Papers.arxiv_2604_05010.isProbabilityMeasure_normalizedVolume`,
  `Papers.arxiv_2604_05010.isProbabilityMeasure_normalizedHausdorffMeasure_two`,
  `Papers.arxiv_2604_05010.normalizedVolume_eq_sum_map`,
  `Papers.arxiv_2604_05010.normalizedHausdorffMeasure_two_eq_sum_map`: Hutchinson's
  overlap-nullity and
  self-similar normalized area theorem.
- `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`, `Papers.arxiv_2604_05010.digitTileIFS`,
  `Papers.arxiv_2604_05010.wordRadixEval`,
  `Papers.arxiv_2604_05010.wordMap_digitTileIFS_apply`,
  `Papers.arxiv_2604_05010.iUnion_translate_attractor_eq_univ_of_crs`,
  `Papers.arxiv_2604_05010.nonempty_interior_and_volume_pos_of_crs`,
  `Papers.arxiv_2604_05010.satisfiesOSC_digitTileIFS_of_crs`,
  `Papers.arxiv_2604_05010.attractor_digitTileIFS_sub_const`,
  `Papers.arxiv_2604_05010.crs_shifted_attractor_properties`:
  discrete cobounded subring CRS digit tiles, plane-covering, positive area, OSC, and shift
  conjugacy.
- `Papers.arxiv_2604_05010.quadTileRoot`, `Papers.arxiv_2604_05010.quadTileSubring`,
  `Papers.arxiv_2604_05010.isDiscreteSubringCRS_quadTileSubring`,
  `Papers.arxiv_2604_05010.gaussSubring`,
  `Papers.arxiv_2604_05010.isDiscreteSubringCRS_gaussSubring_primitive`,
  `Papers.arxiv_2604_05010.isDiscreteSubringCRS_gaussSubring_two`: arithmetic CRS instantiations
  for
  $\mathbb{Z}[\lambda_{N, \ell}]$ and $\mathbb{Z}[i]$.

## Source correspondence

- `sec:family`, `ex:twin-dragon`, `sec:family-N`, `sec:metallic`, `thm:metallic`:
  planar Hausdorff/Lebesgue identification, self-similar measure fixed-point equation, Open Set
  Condition, lattice tiling, and $\mathbb{Z}[\lambda_{N, \ell}]$ / $\mathbb{Z}[i]$ CRS tiles.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section PlanarHausdorffAndSimilarityScaling

open MeasureTheory Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal ComplexConjugate

/-- On $\mathbb{C}$, the two-dimensional Euclidean Hausdorff measure coincides with Lebesgue
measure. -/
theorem euclideanHausdorffMeasure_two_complex :
    (Measure.euclideanHausdorffMeasure 2 : Measure ℂ) = volume := by
  simpa [Complex.finrank_real_complex] using
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ))

/-- On $\mathbb{C}$, Lebesgue measure equals $\frac{\pi}{4}$ times the raw two-dimensional Hausdorff
measure $\mathcal{H}^2$. -/
theorem volume_complex_eq_smul_hausdorffMeasure_two :
    (volume : Measure ℂ) =
      ENNReal.ofReal (Real.pi / 4) • (Measure.hausdorffMeasure 2 : Measure ℂ) := by
  rw [← euclideanHausdorffMeasure_two_complex,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2]
  congr 1
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

/-- For every subset $K \subseteq \mathbb{C}$, the normalized restricted Lebesgue measure
$(\mathrm{vol}\,K)^{-1} \cdot \mathrm{vol}|_K$ coincides with the normalized restricted
two-dimensional Hausdorff measure $(\mathcal{H}^2(K))^{-1} \cdot \mathcal{H}^2|_K$. -/
theorem normalizedVolume_eq_normalizedHausdorffMeasure_two (K : Set ℂ) :
    (volume K)⁻¹ • volume.restrict K =
      (Measure.hausdorffMeasure 2 K)⁻¹ • (Measure.hausdorffMeasure 2).restrict K := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.pi / 4)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [volume_complex_eq_smul_hausdorffMeasure_two, smul_apply, smul_eq_mul, Measure.restrict_smul,
    smul_smul, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc0 hctop, mul_one]

/-- Lebesgue measure of a preimage under complex multiplication $z \mapsto a z$ ($a \ne 0$) scales
by $\|a\|^{-2}$. -/
theorem volume_preimage_mul_complex {a : ℂ} (ha : a ≠ 0) (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * z) ⁻¹' E) = ENNReal.ofReal (‖a‖⁻¹ ^ 2) * volume E := by
  have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : Circle := ⟨a / ‖a‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hnorm])⟩
  have hdecomp : (fun z : ℂ ↦ a * z) = (fun w : ℂ ↦ ‖a‖ • w) ∘ _root_.rotation u := by
    ext z
    simp only [Function.comp_apply, _root_.rotation_apply, Complex.real_smul]
    change a * z = (‖a‖ : ℂ) * ((a / ‖a‖) * z)
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)]
  rw [hdecomp, Set.preimage_comp,
    (_root_.rotation u).measurePreserving.measure_preimage_emb
      (_root_.rotation u).toHomeomorph.measurableEmbedding,
    addHaar_preimage_smul volume hnorm, Complex.finrank_real_complex, inv_pow,
    abs_of_pos (inv_pos.mpr (pow_pos hpos 2))]

/-- Lebesgue measure of an image under complex multiplication $z \mapsto a z$ ($a \ne 0$) scales by
$\|a\|^2$. -/
theorem volume_image_mul_complex {a : ℂ} (ha : a ≠ 0) (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * z) '' E) = ENNReal.ofReal (‖a‖ ^ 2) * volume E := by
  have himg : (fun z : ℂ ↦ a * z) '' E = (fun z : ℂ ↦ a⁻¹ * z) ⁻¹' E := by
    ext w
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ by rwa [← hzw, inv_mul_cancel_left₀ ha],
      fun hw ↦ ⟨a⁻¹ * w, hw, mul_inv_cancel_left₀ ha w⟩⟩
  rw [himg, volume_preimage_mul_complex (inv_ne_zero ha), norm_inv, inv_inv]

/-- Lebesgue measure of a preimage under an orientation-preserving complex similarity
$g(z) = a (s z + t)$ with $a \ne 0$ and $\|s\| = 1$. -/
theorem volume_preimage_complexSimilarity {a s t : ℂ} (ha : a ≠ 0) (hs : ‖s‖ = 1) (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * (s * z + t)) ⁻¹' E) = ENNReal.ofReal (‖a‖⁻¹ ^ 2) * volume E := by
  let u : Circle := ⟨s, mem_sphere_zero_iff_norm.mpr hs⟩
  have hcomp : (fun z : ℂ ↦ a * (s * z + t)) =
      (fun w : ℂ ↦ a * w) ∘ (fun w : ℂ ↦ w + t) ∘ _root_.rotation u := rfl
  rw [hcomp, Set.preimage_comp, Set.preimage_comp,
    (_root_.rotation u).measurePreserving.measure_preimage_emb
      (_root_.rotation u).toHomeomorph.measurableEmbedding,
    measure_preimage_add_right, volume_preimage_mul_complex ha]

/-- Lebesgue measure of an image under an orientation-preserving complex similarity
$g(z) = a (s z + t)$ with $a \ne 0$ and $\|s\| = 1$. -/
theorem volume_image_complexSimilarity {a s t : ℂ} (ha : a ≠ 0) (hs : ‖s‖ = 1) (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * (s * z + t)) '' E) = ENNReal.ofReal (‖a‖ ^ 2) * volume E := by
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (hs ▸ one_ne_zero)
  have himg : (fun z : ℂ ↦ a * (s * z + t)) '' E =
      (fun w : ℂ ↦ s⁻¹ * (a⁻¹ * w - t)) ⁻¹' E := by
    ext w
    simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ⟨s⁻¹ * (a⁻¹ * w - t), hw, ?_⟩⟩
    · rwa [← hzw, inv_mul_cancel_left₀ ha, add_sub_cancel_right, inv_mul_cancel_left₀ hs0]
    · rw [mul_inv_cancel_left₀ hs0, sub_add_cancel, mul_inv_cancel_left₀ ha]
  have hrew : (fun w : ℂ ↦ s⁻¹ * (a⁻¹ * w - t)) =
      fun w : ℂ ↦ a⁻¹ * (s⁻¹ * w + (-a * s⁻¹ * t)) := by
    ext w
    rw [mul_add, mul_sub]
    have hterm : a⁻¹ * (-a * s⁻¹ * t) = -(s⁻¹ * t) := by
      calc a⁻¹ * (-a * s⁻¹ * t) = -(a⁻¹ * (a * (s⁻¹ * t))) := by ring
        _ = -(s⁻¹ * t) := by rw [inv_mul_cancel_left₀ ha]
    rw [hterm]
    ring
  have hsinv : ‖s⁻¹‖ = 1 := by rw [norm_inv, hs, inv_one]
  rw [himg, hrew, volume_preimage_complexSimilarity (inv_ne_zero ha) hsinv, norm_inv, inv_inv]

/-- Lebesgue measure of a preimage under an orientation-reversing complex anti-similarity
$g(z) = a (s \overline{z} + t)$ with $a \ne 0$ and $\|s\| = 1$. -/
theorem volume_preimage_complexAntiSimilarity {a s t : ℂ} (ha : a ≠ 0) (hs : ‖s‖ = 1)
    (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * (s * conj z + t)) ⁻¹' E) =
      ENNReal.ofReal (‖a‖⁻¹ ^ 2) * volume E := by
  have hcomp : (fun z : ℂ ↦ a * (s * conj z + t)) =
      (fun w : ℂ ↦ a * (s * w + t)) ∘ Complex.conjLIE := rfl
  rw [hcomp, Set.preimage_comp,
    Complex.conjLIE.measurePreserving.measure_preimage_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding,
    volume_preimage_complexSimilarity ha hs]

/-- Lebesgue measure of an image under an orientation-reversing complex anti-similarity
$g(z) = a (s \overline{z} + t)$ with $a \ne 0$ and $\|s\| = 1$. -/
theorem volume_image_complexAntiSimilarity {a s t : ℂ} (ha : a ≠ 0) (hs : ‖s‖ = 1) (E : Set ℂ) :
    volume ((fun z : ℂ ↦ a * (s * conj z + t)) '' E) = ENNReal.ofReal (‖a‖ ^ 2) * volume E := by
  have himg : (fun z : ℂ ↦ a * (s * conj z + t)) '' E =
      (fun w : ℂ ↦ a * (s * w + t)) '' (Complex.conjLIE '' E) := by
    rw [← Set.image_comp]
    rfl
  have hconj : volume (Complex.conjLIE '' E) = volume E := by
    have hpre : Complex.conjLIE ⁻¹' E = Complex.conjLIE '' E := by
      ext z
      simp only [mem_preimage, mem_image, Complex.conjLIE_apply]
      exact ⟨fun hz ↦ ⟨conj z, hz, Complex.conj_conj z⟩,
        fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, Complex.conj_conj]⟩
    rw [← hpre, Complex.conjLIE.measurePreserving.measure_preimage_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding]
  rw [himg, volume_image_complexSimilarity ha hs, hconj]

end PlanarHausdorffAndSimilarityScaling

section HutchinsonNormalizedVolume

open MeasureTheory Measure Set
open scoped ENNReal

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Auxiliary subadditivity sharpness: if finitely many null-measurable sets $(A_i)_{i \in \iota}$
have finite measure and satisfy $\sum_{i \in \iota} \mu(A_i) \le \mu(\bigcup_{i \in \iota} A_i)$,
then their pairwise intersections are $\mu$-null. -/
private lemma measure_inter_eq_zero_of_sum_le_iUnion {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {A : ι → Set α}
    (hmeas : ∀ i : ι, NullMeasurableSet (A i) μ)
    (hfin : ∀ i : ι, μ (A i) ≠ ⊤)
    (hsum : ∑ i : ι, μ (A i) ≤ μ (⋃ i : ι, A i))
    {i j : ι} (hij : i ≠ j) :
    μ (A i ∩ A j) = 0 := by
  classical
  let rest : Finset ι := (Finset.univ.erase j).erase i
  have hij_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hcov : (⋃ k : ι, A k) = (A i ∪ A j) ∪ ⋃ k ∈ rest, A k := by
    ext x
    simp only [mem_iUnion, mem_union, rest, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · exact Or.inl (Or.inl (hki ▸ hk))
      · by_cases hkj : k = j
        · exact Or.inl (Or.inr (hkj ▸ hk))
        · exact Or.inr ⟨k, ⟨hki, hkj⟩, hk⟩
    · rintro ((hk | hk) | ⟨k, _, hk⟩)
      · exact ⟨i, hk⟩
      · exact ⟨j, hk⟩
      · exact ⟨k, hk⟩
  have hle_union : μ (⋃ k : ι, A k) ≤ μ (A i ∪ A j) + ∑ k ∈ rest, μ (A k) := by
    rw [hcov]
    exact (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le rest A) _)
  have hsum_split : ∑ k : ι, μ (A k) = μ (A i) + μ (A j) + ∑ k ∈ rest, μ (A k) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ μ (A k)) (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ μ (A k)) hij_mem]
    change μ (A j) + (μ (A i) + ∑ k ∈ rest, μ (A k)) = μ (A i) + μ (A j) + ∑ k ∈ rest, μ (A k)
    ac_rfl
  have hrest_fin : (∑ k ∈ rest, μ (A k)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun k _ ↦ (hfin k).lt_top).ne
  have hunion_fin : μ (A i ∪ A j) ≠ ⊤ :=
    ((measure_union_le (A i) (A j)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(hfin i).lt_top, (hfin j).lt_top⟩)).ne
  have hle_pair : μ (A i) + μ (A j) ≤ μ (A i ∪ A j) := by
    have h1 : μ (A i) + μ (A j) + ∑ k ∈ rest, μ (A k) ≤
        μ (A i ∪ A j) + ∑ k ∈ rest, μ (A k) := by
      rw [← hsum_split]
      exact hsum.trans hle_union
    exact (ENNReal.add_le_add_iff_right hrest_fin).mp h1
  have hident := measure_union_add_inter₀ (A i) (hmeas j)
  have hzero_le : μ (A i ∪ A j) + μ (A i ∩ A j) ≤ μ (A i ∪ A j) + 0 := by
    rw [hident, add_zero]
    exact hle_pair
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hunion_fin).mp hzero_le)

/-- **Hutchinson's overlap-nullity theorem at similarity dimension $2$**: for a finite nonempty
family $f : \iota \to \mathbb{C} \to \mathbb{C}$ of continuous maps scaling Lebesgue measure of
every subset by $|\iota|^{-1}$ and a compact self-similar set $K = \bigcup_{i \in \iota} f_i(K)$,
all pairwise overlaps $f_i(K) \cap f_j(K)$ ($i \ne j$) have Lebesgue measure zero. -/
theorem volume_inter_image_eq_zero_of_selfSimilar {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℂ → ℂ} (hf_cont : ∀ i : ι, Continuous (f i))
    (hf_vol : ∀ (i : ι) (E : Set ℂ), volume (f i '' E) = (Fintype.card ι : ℝ≥0∞)⁻¹ * volume E)
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_eq : K = ⋃ i : ι, f i '' K)
    {i j : ι} (hij : i ≠ j) :
    volume (f i '' K ∩ f j '' K) = 0 := by
  have hcard0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmeas : ∀ k : ι, NullMeasurableSet (f k '' K) volume := fun k ↦
    (hK_comp.image (hf_cont k)).isClosed.measurableSet.nullMeasurableSet
  have hfin : ∀ k : ι, volume (f k '' K) ≠ ⊤ := fun k ↦
    (hK_comp.image (hf_cont k)).measure_lt_top.ne
  have hsum : ∑ k : ι, volume (f k '' K) ≤ volume (⋃ k : ι, f k '' K) := by
    simp_rw [hf_vol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hcard0 hcard_top, one_mul, ← hK_eq]
    exact le_rfl
  exact measure_inter_eq_zero_of_sum_le_iUnion hmeas hfin hsum hij

/-- For any compact set $K \subseteq \mathbb{C}$ with $\mathrm{vol}(K) > 0$, the normalized
restricted Lebesgue measure $(\mathrm{vol}\,K)^{-1} \cdot \mathrm{vol}|_K$ is a probability
measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_normalizedVolume {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_pos : 0 < volume K) :
    IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hK_pos.ne' hK_comp.measure_lt_top.ne]

/-- For any compact set $K \subseteq \mathbb{C}$ with $\mathrm{vol}(K) > 0$, the normalized
restricted two-dimensional Hausdorff measure $(\mathcal{H}^2(K))^{-1} \cdot \mathcal{H}^2|_K$ is a
probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_normalizedHausdorffMeasure_two {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_pos : 0 < volume K) :
    IsProbabilityMeasure
      ((Measure.hausdorffMeasure 2 K)⁻¹ • (Measure.hausdorffMeasure 2).restrict K) := by
  rw [← normalizedVolume_eq_normalizedHausdorffMeasure_two K]
  exact isProbabilityMeasure_normalizedVolume hK_comp hK_pos

/-- **Normalized Lebesgue = Self-Similar Measure Theorem (Hutchinson 1981, §5)**:
let $f : \iota \to \mathbb{C} \to \mathbb{C}$ be a finite nonempty family of continuous maps
scaling Lebesgue measure of every subset by $|\iota|^{-1}$, and let
$K = \bigcup_{i \in \iota} f_i(K)$ be a compact self-similar set. Then the normalized restricted
Lebesgue measure $\nu := (\mathrm{vol}\,K)^{-1} \cdot \mathrm{vol}|_K$ (a probability measure
whenever $\mathrm{vol}(K) > 0$) satisfies the equal-weight self-similar fixed-point equation
$\nu = \sum_{i \in \iota} |\iota|^{-1} \cdot \nu.\mathrm{map}(f_i)$. -/
theorem normalizedVolume_eq_sum_map {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℂ → ℂ} (hf_cont : ∀ i : ι, Continuous (f i))
    (hf_vol : ∀ (i : ι) (E : Set ℂ), volume (f i '' E) = (Fintype.card ι : ℝ≥0∞)⁻¹ * volume E)
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_eq : K = ⋃ i : ι, f i '' K) :
    ((volume K)⁻¹ • volume.restrict K) =
      ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ((volume K)⁻¹ • volume.restrict K).map (f i) := by
  set ν : Measure ℂ := (volume K)⁻¹ • volume.restrict K
  ext s hs
  rw [finset_sum_measure_apply]
  have hterm : ∀ i : ι,
      (((Fintype.card ι : ℝ≥0∞)⁻¹ • ν.map (f i)) s) =
        (volume K)⁻¹ * volume (s ∩ f i '' K) := fun i ↦ by
    rw [smul_apply, Measure.map_apply (hf_cont i).measurable hs, smul_apply,
      Measure.restrict_apply (hs.preimage (hf_cont i).measurable), smul_eq_mul, smul_eq_mul]
    have himg : f i '' (f i ⁻¹' s ∩ K) = s ∩ f i '' K := by
      ext w
      simp only [mem_image, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨z, ⟨hzs, hzK⟩, hzw⟩ ↦ ⟨hzw ▸ hzs, z, hzK, hzw⟩,
        fun ⟨hws, z, hzK, hzw⟩ ↦ ⟨z, ⟨hzw.symm ▸ hws, hzK⟩, hzw⟩⟩
    have hvol_i := hf_vol i (f i ⁻¹' s ∩ K)
    rw [himg] at hvol_i
    calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ((volume K)⁻¹ * volume (f i ⁻¹' s ∩ K))
        = (volume K)⁻¹ * ((Fintype.card ι : ℝ≥0∞)⁻¹ * volume (f i ⁻¹' s ∩ K)) := by ac_rfl
      _ = (volume K)⁻¹ * volume (s ∩ f i '' K) := by rw [← hvol_i]
  simp_rw [hterm, ← Finset.mul_sum]
  have haed : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
      AEDisjoint volume (s ∩ f i '' K) (s ∩ f j '' K) := fun i _ j _ hij ↦
    measure_mono_null (t := f i '' K ∩ f j '' K)
      (fun z ⟨⟨_, hzi⟩, ⟨_, hzj⟩⟩ ↦ ⟨hzi, hzj⟩)
      (volume_inter_image_eq_zero_of_selfSimilar hf_cont hf_vol hK_comp hK_eq hij)
  have hnm : ∀ i ∈ (Finset.univ : Finset ι), NullMeasurableSet (s ∩ f i '' K) volume :=
    fun i _ ↦ (hs.inter (hK_comp.image (hf_cont i)).isClosed.measurableSet).nullMeasurableSet
  rw [← measure_biUnion_finset₀ (s := Finset.univ) haed hnm]
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), s ∩ f i '' K) = s ∩ K := by
    conv_rhs => rw [hK_eq]
    ext z
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨i, hzs, hzi⟩ ↦ ⟨hzs, i, hzi⟩, fun ⟨hzs, i, hzi⟩ ↦ ⟨i, hzs, hzi⟩⟩
  rw [hunion, smul_apply, Measure.restrict_apply hs, smul_eq_mul]

/-- Normalized two-dimensional Hausdorff measure form of
`Papers.arxiv_2604_05010.normalizedVolume_eq_sum_map`. -/
theorem normalizedHausdorffMeasure_two_eq_sum_map {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℂ → ℂ} (hf_cont : ∀ i : ι, Continuous (f i))
    (hf_vol : ∀ (i : ι) (E : Set ℂ), volume (f i '' E) = (Fintype.card ι : ℝ≥0∞)⁻¹ * volume E)
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_eq : K = ⋃ i : ι, f i '' K) :
    ((Measure.hausdorffMeasure 2 K)⁻¹ • (Measure.hausdorffMeasure 2).restrict K) =
      ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ((Measure.hausdorffMeasure 2 K)⁻¹ •
          (Measure.hausdorffMeasure 2).restrict K).map (f i) := by
  rw [← normalizedVolume_eq_normalizedHausdorffMeasure_two K]
  exact normalizedVolume_eq_sum_map hf_cont hf_vol hK_comp hK_eq

end HutchinsonNormalizedVolume

section DiscreteSubringDigitTiles

open MeasureTheory Measure Metric Set TopologicalSpace Filter
open scoped ENNReal NNReal Topology

/-- Complete residue system (CRS) digit data over a discrete cobounded subring $L \subseteq
\mathbb{C}$ for an expanding base $\lambda \in L$ ($|\lambda|^2 = N = |\iota| \ge 2$):
- $L$ is discrete in the subspace topology of $\mathbb{C}$,
- $L$ is cobounded in $\mathbb{C}$ (every $z \in \mathbb{C}$ lies within bounded distance
  $R_{\mathrm{cov}}$ of some $q \in L$),
- $\lambda \in L$ satisfies $\|\lambda\|^2 = |\iota| \ge 2$,
- $d : \iota \to \mathbb{C}$ takes values in $L$, is pairwise incongruent modulo $\lambda L$
  (if $d_i - d_j \in \lambda L$ then $i = j$), and covers every coset of $\lambda L$ in $L$
  (every $x \in L$ satisfies $x - d_i \in \lambda L$ for some $i \in \iota$). -/
@[expose]
def IsDiscreteSubringCRS {ι : Type*} [Fintype ι] (L : Subring ℂ) (lam : ℂ) (d : ι → ℂ) : Prop :=
  DiscreteTopology L ∧
    (∃ R_cov : ℝ, 0 ≤ R_cov ∧ ∀ z : ℂ, ∃ q ∈ L, ‖z - q‖ ≤ R_cov) ∧
    2 ≤ Fintype.card ι ∧
    lam ∈ L ∧
    ‖lam‖ ^ 2 = (Fintype.card ι : ℝ) ∧
    (∀ i : ι, d i ∈ L) ∧
    (∀ i j : ι, (∃ q ∈ L, d i - d j = lam * q) → i = j) ∧
    (∀ x ∈ L, ∃ i : ι, ∃ q ∈ L, x - d i = lam * q)

/-- Definitional equality for `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`. -/
lemma isDiscreteSubringCRS_def {ι : Type*} [Fintype ι] (L : Subring ℂ) (lam : ℂ) (d : ι → ℂ) :
    IsDiscreteSubringCRS L lam d =
      (DiscreteTopology L ∧
        (∃ R_cov : ℝ, 0 ≤ R_cov ∧ ∀ z : ℂ, ∃ q ∈ L, ‖z - q‖ ≤ R_cov) ∧
        2 ≤ Fintype.card ι ∧
        lam ∈ L ∧
        ‖lam‖ ^ 2 = (Fintype.card ι : ℝ) ∧
        (∀ i : ι, d i ∈ L) ∧
        (∀ i j : ι, (∃ q ∈ L, d i - d j = lam * q) → i = j) ∧
        (∀ x ∈ L, ∃ i : ι, ∃ q ∈ L, x - d i = lam * q)) :=
  rfl

/-- Simp characterization of `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`. -/
@[simp, grind =]
lemma isDiscreteSubringCRS_iff {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ} {d : ι → ℂ} :
    IsDiscreteSubringCRS L lam d ↔
      DiscreteTopology L ∧
        (∃ R_cov : ℝ, 0 ≤ R_cov ∧ ∀ z : ℂ, ∃ q ∈ L, ‖z - q‖ ≤ R_cov) ∧
        2 ≤ Fintype.card ι ∧
        lam ∈ L ∧
        ‖lam‖ ^ 2 = (Fintype.card ι : ℝ) ∧
        (∀ i : ι, d i ∈ L) ∧
        (∀ i j : ι, (∃ q ∈ L, d i - d j = lam * q) → i = j) ∧
        (∀ x ∈ L, ∃ i : ι, ∃ q ∈ L, x - d i = lam * q) :=
  Iff.rfl

/-- The index type of a `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` is nonempty. -/
lemma IsDiscreteSubringCRS.nonempty {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ} {d : ι → ℂ}
    (h : IsDiscreteSubringCRS L lam d) : Nonempty ι :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h.2.2.1)

/-- For any `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`, $\|\lambda\| > 1$. -/
lemma IsDiscreteSubringCRS.one_lt_norm {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ}
    {d : ι → ℂ} (h : IsDiscreteSubringCRS L lam d) : 1 < ‖lam‖ := by
  have hcard : 2 ≤ Fintype.card ι := h.2.2.1
  have hsq : (1 : ℝ) ^ 2 < ‖lam‖ ^ 2 := by
    rw [one_pow, h.2.2.2.2.1]
    exact_mod_cast (show 1 < Fintype.card ι by omega)
  nlinarith [norm_nonneg lam]

/-- For any `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`, $\lambda \ne 0$. -/
lemma IsDiscreteSubringCRS.lam_ne_zero {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ}
    {d : ι → ℂ} (h : IsDiscreteSubringCRS L lam d) : lam ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans h.one_lt_norm).ne'

/-- For any `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`, $0 < \|\lambda^{-1}\| < 1$. -/
lemma IsDiscreteSubringCRS.inv_norm_bounds {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ}
    {d : ι → ℂ} (h : IsDiscreteSubringCRS L lam d) :
    0 < ‖lam⁻¹‖ ∧ ‖lam⁻¹‖ < 1 := by
  rw [norm_inv]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h.one_lt_norm), inv_lt_one_of_one_lt₀ h.one_lt_norm⟩

/-- The self-similar digit-tile IFS on $\mathbb{C}$ with expansion base $\lambda$ and digit family
$t : \iota \to \mathbb{C}$, defined by $f_i(z) = \lambda^{-1}(z + t_i)$. -/
@[expose]
noncomputable def digitTileIFS {ι : Type*} (lam : ℂ) (t : ι → ℂ) (i : ι) (z : ℂ) : ℂ :=
  lam⁻¹ * (z + t i)

/-- Definitional equality for `Papers.arxiv_2604_05010.digitTileIFS`. -/
lemma digitTileIFS_def {ι : Type*} (lam : ℂ) (t : ι → ℂ) :
    digitTileIFS lam t = fun (i : ι) (z : ℂ) ↦ lam⁻¹ * (z + t i) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2604_05010.digitTileIFS`. -/
@[simp, grind =]
lemma digitTileIFS_apply {ι : Type*} (lam : ℂ) (t : ι → ℂ) (i : ι) (z : ℂ) :
    digitTileIFS lam t i z = lam⁻¹ * (z + t i) :=
  rfl

/-- Each branch of `Papers.arxiv_2604_05010.digitTileIFS` is a contracting similarity with ratio
$\|\lambda^{-1}\|$
whenever $\|\lambda\| > 1$. -/
theorem isContractingSimilarity_digitTileIFS {ι : Type*} {lam : ℂ} (hlam : 1 < ‖lam‖)
    (t : ι → ℂ) (i : ι) :
    IsContractingSimilarity ‖lam⁻¹‖ (digitTileIFS lam t i) := by
  rw [norm_inv]
  refine ⟨inv_pos.mpr (zero_lt_one.trans hlam), inv_lt_one_of_one_lt₀ hlam, fun x y ↦ ?_⟩
  simp only [digitTileIFS_apply, dist_eq_norm]
  rw [show lam⁻¹ * (x + t i) - lam⁻¹ * (y + t i) = lam⁻¹ * (x - y) by ring, norm_mul, norm_inv]

/-- Hyperbolicity of `Papers.arxiv_2604_05010.digitTileIFS` with contraction factor
$\max(\|\lambda^{-1}\|, 0) < 1$
whenever $\|\lambda\| > 1$. -/
theorem isHyperbolicIFSWith_digitTileIFS {ι : Type*} {lam : ℂ} (hlam : 1 < ‖lam‖)
    (t : ι → ℂ) :
    IsHyperbolicIFSWith (Real.toNNReal ‖lam⁻¹‖) (digitTileIFS lam t) := by
  refine ⟨Real.toNNReal_lt_one.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlam),
    fun i ↦ (isContractingSimilarity_digitTileIFS hlam t i).lipschitzWith⟩

/-- Hyperbolicity (`Dynamics.IsHyperbolicIFS`) of `Papers.arxiv_2604_05010.digitTileIFS` whenever
$\|\lambda\| > 1$. -/
theorem isHyperbolicIFS_digitTileIFS {ι : Type*} {lam : ℂ} (hlam : 1 < ‖lam‖)
    (t : ι → ℂ) :
    IsHyperbolicIFS (digitTileIFS lam t) :=
  (isHyperbolicIFSWith_digitTileIFS hlam t).isHyperbolicIFS

/-- Level-$|w|$ radix integer $\sum_{r = 0}^{|w| - 1} \lambda^{|w| - 1 - r} d_{w_r}$ associated
with a finite word $w \in \iota^*$. -/
@[expose]
def wordRadixEval {ι : Type*} (lam : ℂ) (d : ι → ℂ) : Word ι → ℂ
  | [] => 0
  | i :: w => lam ^ w.length * d i + wordRadixEval lam d w

/-- Definitional base case for `Papers.arxiv_2604_05010.wordRadixEval`. -/
@[simp, grind =]
lemma wordRadixEval_nil {ι : Type*} (lam : ℂ) (d : ι → ℂ) :
    wordRadixEval lam d ([] : Word ι) = 0 :=
  rfl

/-- Definitional step case for `Papers.arxiv_2604_05010.wordRadixEval`. -/
@[simp, grind =]
lemma wordRadixEval_cons {ι : Type*} (lam : ℂ) (d : ι → ℂ) (i : ι) (w : Word ι) :
    wordRadixEval lam d (i :: w) = lam ^ w.length * d i + wordRadixEval lam d w :=
  rfl

private lemma wordRadixEval_append_singleton {ι : Type*} (lam : ℂ) (d : ι → ℂ) (w : Word ι)
    (i : ι) :
    wordRadixEval lam d (w ++ [i]) = d i + lam * wordRadixEval lam d w := by
  induction w with
  | nil => simp
  | cons j u ih =>
    simp only [List.cons_append, wordRadixEval_cons, List.length_append, List.length_singleton,
      ih, pow_succ']
    ring

private lemma wordRadixEval_mem {ι : Type*} {L : Subring ℂ} {lam : ℂ} {d : ι → ℂ}
    (hlam : lam ∈ L) (hd : ∀ i : ι, d i ∈ L) (w : Word ι) :
    wordRadixEval lam d w ∈ L := by
  induction w with
  | nil => exact L.zero_mem
  | cons i w ih => exact L.add_mem (L.mul_mem (L.pow_mem hlam w.length) (hd i)) ih

/-- Exact evaluation of the iterated word map of `Papers.arxiv_2604_05010.digitTileIFS`:
$f_w(z) = (\lambda^{-1})^{|w|} (z + \mathrm{wordRadixEval}(\lambda, d, w))$. -/
theorem wordMap_digitTileIFS_apply {ι : Type*} {lam : ℂ} (hlam0 : lam ≠ 0) (d : ι → ℂ)
    (w : Word ι) (z : ℂ) :
    wordMap (digitTileIFS lam d) w z =
      (lam⁻¹) ^ w.length * (z + wordRadixEval lam d w) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordMap_cons, Function.comp_apply, ih, digitTileIFS_apply, List.length_cons,
      pow_succ', wordRadixEval_cons]
    have hpow : (lam⁻¹) ^ w.length * lam ^ w.length = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hlam0, one_pow]
    calc lam⁻¹ * ((lam⁻¹) ^ w.length * (z + wordRadixEval lam d w) + d i)
        = (lam⁻¹ * (lam⁻¹) ^ w.length) * (z + wordRadixEval lam d w) +
            lam⁻¹ * (1 * d i) := by ring
      _ = (lam⁻¹ * (lam⁻¹) ^ w.length) * (z + wordRadixEval lam d w) +
            lam⁻¹ * (((lam⁻¹) ^ w.length * lam ^ w.length) * d i) := by rw [hpow]
      _ = (lam⁻¹ * (lam⁻¹) ^ w.length) *
            (z + (lam ^ w.length * d i + wordRadixEval lam d w)) := by ring

/-- Under `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`, for every $k \in \mathbb{N}$ and $x \in
L$, there exists
a word $w \in \iota^k$ such that $x - \mathrm{wordRadixEval}(\lambda, d, w) \in \lambda^k L$. -/
private lemma crs_exists_wordRadixEval_mod_pow {ι : Type*} [Fintype ι] {L : Subring ℂ} {lam : ℂ}
    {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) (k : ℕ) :
    ∀ x ∈ L, ∃ w : Word ι, w.length = k ∧ ∃ q ∈ L, x - wordRadixEval lam d w = lam ^ k * q := by
  have hsurj1 := hcrs.2.2.2.2.2.2.2
  induction k with
  | zero =>
    intro x hxL
    exact ⟨[], rfl, x, hxL, by simp⟩
  | succ k ih =>
    intro x hxL
    obtain ⟨i, q₁, hq₁L, hxq₁⟩ := hsurj1 x hxL
    obtain ⟨u, hulen, q₂, hq₂L, hq₁u⟩ := ih q₁ hq₁L
    refine ⟨u ++ [i], by simp [hulen], q₂, hq₂L, ?_⟩
    rw [wordRadixEval_append_singleton, pow_succ']
    linear_combination hxq₁ + lam * hq₁u

/-- Every discrete subring $L \subseteq \mathbb{C}$ is countable, and bounded subsets of $L$ are
finite. -/
private lemma discrete_subring_countable_and_bounded_finite {L : Subring ℂ}
    (hdisc : DiscreteTopology L) :
    (L : Set ℂ).Countable ∧ ∀ R : ℝ, {q : ℂ | q ∈ L ∧ ‖q‖ ≤ R}.Finite := by
  have : DiscreteTopology L := hdisc
  have hcountL : Countable L := countable_of_Lindelof_of_discrete
  have hcount : (L : Set ℂ).Countable := Set.countable_coe_iff.mp hcountL
  refine ⟨hcount, fun R ↦ ?_⟩
  let K : Set ℂ := closedBall 0 (max R 0)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (max R 0)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(0 : L)} : Set L))
  have h0U : (0 : ℂ) ∈ U := by
    have : (0 : L) ∈ (Subtype.val : L → ℂ) ⁻¹' U := by rw [hU_eq]; exact mem_singleton 0
    simpa using this
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hsep : ∀ x ∈ L, ∀ y ∈ L, dist x y < ε → x = y := by
    intro x hx y hy hdist
    have hsubL : x - y ∈ L := L.sub_mem hx hy
    have hmemU : (⟨x - y, hsubL⟩ : L) ∈ (Subtype.val : L → ℂ) ⁻¹' U := by
      change x - y ∈ U
      apply hballU
      simpa [dist_eq_norm] using hdist
    rw [hU_eq, mem_singleton_iff] at hmemU
    exact sub_eq_zero.mp (congr_arg Subtype.val hmemU)
  have hclosedL : IsClosed (L : Set ℂ) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨w, hwL, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
    have hcauchy : ∀ x ∈ L, ∀ y ∈ L, dist z x < ε / 2 → dist z y < ε / 2 → x = y := by
      intro x hx y hy hzx hzy
      exact hsep x hx y hy ((dist_triangle_left x y z).trans_lt (by linarith))
    have hzw0 : z = w := by
      by_contra hne
      have hpos : 0 < dist z w := dist_pos.mpr hne
      obtain ⟨w', hw'L, hzw'⟩ := Metric.mem_closure_iff.mp hz (min (ε / 2) (dist z w))
        (lt_min (half_pos hε) hpos)
      have hww' : w = w' := hcauchy w hwL w' hw'L hzw (hzw'.trans_le (min_le_left _ _))
      subst hww'
      exact (lt_irrefl (dist z w)) (hzw'.trans_le (min_le_right _ _))
    exact hzw0 ▸ hwL
  have hcomp_inter : IsCompact (K ∩ (L : Set ℂ)) := hK_comp.inter_right hclosedL
  obtain ⟨F, hF_cov⟩ :=
    hcomp_inter.elim_finite_subcover (fun x : ↥(K ∩ (L : Set ℂ)) ↦ ball (x : ℂ) (ε / 2))
      (fun _ ↦ isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos hε)⟩)
  refine (F.image (Subtype.val : ↥(K ∩ (L : Set ℂ)) → ℂ)).finite_toSet.subset fun q ⟨hqL, hqR⟩ ↦ ?_
  have hqKL : q ∈ K ∩ (L : Set ℂ) :=
    ⟨mem_closedBall.mpr (by simpa using hqR.trans (le_max_left R 0)), hqL⟩
  rcases mem_iUnion₂.mp (hF_cov hqKL) with ⟨x, hxF, hqx⟩
  have hqx_eq : q = (x : ℂ) := hsep q hqL (x : ℂ) x.2.2
    (by simpa [dist_comm] using (mem_ball.mp hqx).trans_le (by linarith))
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxF, hqx_eq.symm⟩)

/-- **Plane-covering by lattice translates (Lagarias–Wang 1996)**:
under `Papers.arxiv_2604_05010.IsDiscreteSubringCRS L lam d`, let $K \subseteq \mathbb{C}$ be the
compact
attractor of `Papers.arxiv_2604_05010.digitTileIFS lam d`. Then $\bigcup_{q \in L} (K + q) =
\mathbb{C}$. -/
theorem iUnion_translate_attractor_eq_univ_of_crs {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) :
    have : Nonempty ι := hcrs.nonempty
    (⋃ q : ↥L,
      (fun w : ℂ ↦ w + (q : ℂ)) ''
        ((isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d).attractor : Set ℂ)) =
      Set.univ := by
  have : Nonempty ι := hcrs.nonempty
  set hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d
  set K : Set ℂ := (hw.attractor : Set ℂ)
  have hK_comp : IsCompact K := hw.attractor.isCompact
  obtain ⟨z₀, hz₀K⟩ := hw.attractor.nonempty
  have hK_eq : K = ⋃ i : ι, digitTileIFS lam d i '' K := (iUnion_image_attractor hw).symm
  obtain ⟨R_cov, hR_cov_nn, hcov⟩ := hcrs.2.1
  have hfin_L := (discrete_subring_countable_and_bounded_finite hcrs.1).2
  have hlam0 : lam ≠ 0 := hcrs.lam_ne_zero
  have hinv_lt : ‖lam⁻¹‖ < 1 := hcrs.inv_norm_bounds.2
  have hinv_nn : 0 ≤ ‖lam⁻¹‖ := norm_nonneg _
  ext z
  simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  have hex_step : ∀ k : ℕ, ∃ q : ℂ, q ∈ L ∧ ∃ x ∈ K,
      ‖z - (x + q)‖ ≤ ‖lam⁻¹‖ ^ k * (R_cov + ‖z₀‖) := fun k ↦ by
    obtain ⟨m, hmL, hdist_m⟩ := hcov (lam ^ k * z)
    obtain ⟨w, hwlen, p, hpL, hmp⟩ := crs_exists_wordRadixEval_mod_pow hcrs k m hmL
    refine ⟨p, hpL, wordMap (digitTileIFS lam d) w z₀, ?_, ?_⟩
    · have hcell : K = ⋃ u ∈ wordsOfLength ι k, ifsCell (digitTileIFS lam d) K u :=
        attractor_eq_iUnion_ifsCell hK_eq k
      rw [hcell]
      exact mem_iUnion₂.mpr ⟨w, hwlen, ⟨z₀, hz₀K, rfl⟩⟩
    · rw [wordMap_digitTileIFS_apply hlam0 d w z₀, hwlen]
      have hid : z - ((lam⁻¹) ^ k * (z₀ + wordRadixEval lam d w) + p) =
          (lam⁻¹) ^ k * ((lam ^ k * z - m) - z₀) := by
        have h1 : wordRadixEval lam d w = m - lam ^ k * p := by linear_combination -hmp
        have hpow_inv : (lam⁻¹) ^ k * lam ^ k = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hlam0, one_pow]
        rw [h1]
        calc z - ((lam⁻¹) ^ k * (z₀ + (m - lam ^ k * p)) + p)
            = z * 1 - (lam⁻¹) ^ k * z₀ - (lam⁻¹) ^ k * m +
                ((lam⁻¹) ^ k * lam ^ k - 1) * p := by ring
          _ = z * ((lam⁻¹) ^ k * lam ^ k) - (lam⁻¹) ^ k * z₀ - (lam⁻¹) ^ k * m +
                (1 - 1) * p := by rw [hpow_inv]
          _ = (lam⁻¹) ^ k * ((lam ^ k * z - m) - z₀) := by ring
      rw [hid, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hinv_nn k)
      exact (norm_sub_le _ _).trans (add_le_add hdist_m le_rfl)
  choose q hqL x hxK hbound using hex_step
  obtain ⟨R_K, hRK⟩ := hK_comp.isBounded.subset_closedBall 0
  let B_q : ℝ := ‖z‖ + max R_K 0 + (R_cov + ‖z₀‖)
  have hq_norm : ∀ k : ℕ, ‖q k‖ ≤ B_q := fun k ↦ by
    have hpow_le : ‖lam⁻¹‖ ^ k ≤ 1 := pow_le_one₀ hinv_nn hinv_lt.le
    have h1 : ‖z - (x k + q k)‖ ≤ R_cov + ‖z₀‖ :=
      (hbound k).trans (mul_le_of_le_one_left (by positivity) hpow_le)
    have hx_le : ‖x k‖ ≤ max R_K 0 := by
      have hmem := hRK (hxK k)
      rw [mem_closedBall_zero_iff] at hmem
      exact hmem.trans (le_max_left R_K 0)
    have htri : ‖q k‖ ≤ ‖z‖ + ‖x k‖ + ‖z - (x k + q k)‖ := by
      calc ‖q k‖ = ‖z - x k - (z - (x k + q k))‖ := by ring_nf
        _ ≤ ‖z - x k‖ + ‖z - (x k + q k)‖ := norm_sub_le _ _
        _ ≤ (‖z‖ + ‖x k‖) + ‖z - (x k + q k)‖ := add_le_add (norm_sub_le _ _) le_rfl
    linarith
  have hfin_q : {p : ℂ | p ∈ L ∧ ‖p‖ ≤ B_q}.Finite := hfin_L B_q
  let S_cov : Set ℂ := ⋃ p ∈ hfin_q.toFinset, (fun w : ℂ ↦ w + p) '' K
  have hS_closed : IsClosed S_cov :=
    isClosed_biUnion_finset fun p _ ↦
      (hK_comp.image (continuous_id.add continuous_const)).isClosed
  have hz_clos : z ∈ closure S_cov := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ ‖lam⁻¹‖ ^ k * (R_cov + ‖z₀‖)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).mul_const (R_cov + ‖z₀‖)
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨k, hk⟩
    refine ⟨x k + q k, mem_iUnion₂.mpr ⟨q k, hfin_q.mem_toFinset.mpr ⟨hqL k, hq_norm k⟩,
      x k, hxK k, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact (hbound k).trans_lt hk
  have hzS : z ∈ S_cov := hS_closed.closure_eq ▸ hz_clos
  rcases mem_iUnion₂.mp hzS with ⟨p, hp_mem, w, hwK, hzw⟩
  exact ⟨⟨p, (hfin_q.mem_toFinset.mp hp_mem).1⟩, w, hwK, hzw⟩

/-- **Positive Lebesgue area and nonempty interior (Lagarias–Wang 1996 / Bandt 1991)**:
under `Papers.arxiv_2604_05010.IsDiscreteSubringCRS L lam d`, the attractor $K$ of
`Papers.arxiv_2604_05010.digitTileIFS lam d`
has nonempty interior and strictly positive Lebesgue measure. -/
theorem nonempty_interior_and_volume_pos_of_crs {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) :
    have : Nonempty ι := hcrs.nonempty
    (interior ((isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d).attractor : Set ℂ)).Nonempty ∧
      0 < volume ((isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d).attractor : Set ℂ) := by
  have : Nonempty ι := hcrs.nonempty
  set hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d
  set K : Set ℂ := (hw.attractor : Set ℂ)
  have hK_comp : IsCompact K := hw.attractor.isCompact
  have : DiscreteTopology L := hcrs.1
  have : Countable L := countable_of_Lindelof_of_discrete
  have hcov_sub : (⋃ q : ↥L, (Homeomorph.addRight (q : ℂ)) '' K) = Set.univ :=
    iUnion_translate_attractor_eq_univ_of_crs hcrs
  obtain ⟨q₀, hq₀_int⟩ := nonempty_interior_of_iUnion_of_closed
    (fun q : ↥L ↦ (hK_comp.image (Homeomorph.addRight (q : ℂ)).continuous).isClosed) hcov_sub
  have hint_K : (interior K).Nonempty := by
    rcases hq₀_int with ⟨y, hy⟩
    rw [← (Homeomorph.addRight (q₀ : ℂ)).image_interior K] at hy
    rcases hy with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have hvol_pos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hint_K).trans_le (measure_mono interior_subset)
  exact ⟨hint_K, hvol_pos⟩

/-- **Bandt's Open Set Condition Theorem** (Bandt 1991):
under `Papers.arxiv_2604_05010.IsDiscreteSubringCRS L lam d`, the self-similar digit-tile IFS
`Papers.arxiv_2604_05010.digitTileIFS lam d` satisfies `Dynamics.SatisfiesOSC`. -/
theorem satisfiesOSC_digitTileIFS_of_crs {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) :
    SatisfiesOSC (digitTileIFS lam d) := by
  have : Nonempty ι := hcrs.nonempty
  set hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d
  set K : Set ℂ := (hw.attractor : Set ℂ)
  have hK_comp : IsCompact K := hw.attractor.isCompact
  have hK_eq : K = ⋃ i : ι, digitTileIFS lam d i '' K := (iUnion_image_attractor hw).symm
  obtain ⟨hint_K, _⟩ := nonempty_interior_and_volume_pos_of_crs hcrs
  have hlam0 : lam ≠ 0 := hcrs.lam_ne_zero
  have hN_eq : ‖lam‖ ^ 2 = (Fintype.card ι : ℝ) := hcrs.2.2.2.2.1
  have hf_vol : ∀ (i : ι) (E : Set ℂ),
      volume (digitTileIFS lam d i '' E) = (Fintype.card ι : ℝ≥0∞)⁻¹ * volume E := by
    intro i E
    have hsim : digitTileIFS lam d i = fun z : ℂ ↦ lam⁻¹ * (1 * z + d i) := by
      ext z; simp [digitTileIFS_apply]
    rw [hsim, volume_image_complexSimilarity (inv_ne_zero hlam0) norm_one E]
    congr 1
    rw [norm_inv, inv_pow, hN_eq, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast]
  let U : Set ℂ := interior K
  have hU_open : IsOpen U := isOpen_interior
  have hU_bdd : Bornology.IsBounded U := hK_comp.isBounded.subset interior_subset
  have hU_ne : U.Nonempty := hint_K
  let branchHomeo : ι → (ℂ ≃ₜ ℂ) := fun i ↦
    (Homeomorph.addRight (d i)).trans (Homeomorph.mulLeft₀ lam⁻¹ (inv_ne_zero hlam0))
  have hbranch_coe : ∀ i : ι, (branchHomeo i : ℂ → ℂ) = digitTileIFS lam d i := fun i ↦ by
    ext z; simp [branchHomeo, digitTileIFS_apply]
  refine ⟨U, hU_open, hU_bdd, hU_ne, ?_, ?_⟩
  · intro i
    have himg_open : IsOpen (digitTileIFS lam d i '' U) := by
      rw [← hbranch_coe i]
      exact (branchHomeo i).isOpenMap U hU_open
    have himg_sub : digitTileIFS lam d i '' U ⊆ K :=
      (image_mono interior_subset).trans (image_attractor_subset hw i)
    exact interior_maximal himg_sub himg_open
  · intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (digitTileIFS lam d i '' U ∩ digitTileIFS lam d j '' U).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hopen_inter : IsOpen (digitTileIFS lam d i '' U ∩ digitTileIFS lam d j '' U) := by
      have hi : IsOpen (digitTileIFS lam d i '' U) := by
        rw [← hbranch_coe i]; exact (branchHomeo i).isOpenMap U hU_open
      have hj : IsOpen (digitTileIFS lam d j '' U) := by
        rw [← hbranch_coe j]; exact (branchHomeo j).isOpenMap U hU_open
      exact hi.inter hj
    have hpos : 0 < volume (digitTileIFS lam d i '' U ∩ digitTileIFS lam d j '' U) :=
      hopen_inter.measure_pos volume hne'
    have hzero : volume (digitTileIFS lam d i '' K ∩ digitTileIFS lam d j '' K) = 0 :=
      volume_inter_image_eq_zero_of_selfSimilar hw.continuous hf_vol hK_comp hK_eq hij
    have hle : volume (digitTileIFS lam d i '' U ∩ digitTileIFS lam d j '' U) ≤ 0 :=
      hzero ▸ measure_mono (inter_subset_inter
        (image_mono interior_subset) (image_mono interior_subset))
    exact hpos.not_ge hle

/-- **Uniform digit-shift conjugacy**: for any expanding base $\lambda \in \mathbb{C}$
($\|\lambda\| > 1$), digit family $d : \iota \to \mathbb{C}$, and shift $c \in \mathbb{C}$, the
attractor of the shifted IFS `digitTileIFS lam (fun i ↦ d i - c)` equals the translate of the
attractor of `digitTileIFS lam d` by $-(\lambda - 1)^{-1} c$, and preserves positive Lebesgue
measure, nonempty interior, and `Dynamics.SatisfiesOSC`. -/
theorem attractor_digitTileIFS_sub_const {ι : Type*} [Finite ι] [Nonempty ι]
    {lam : ℂ} (hlam : 1 < ‖lam‖) (d : ι → ℂ) (c : ℂ) :
    let hw := isHyperbolicIFS_digitTileIFS hlam d
    let hw_shift := isHyperbolicIFS_digitTileIFS hlam (fun i : ι ↦ d i - c)
    let shift : ℂ := -((lam - 1)⁻¹ * c)
    ((hw_shift.attractor : Set ℂ) = (Homeomorph.addRight shift) '' (hw.attractor : Set ℂ)) ∧
      (volume (hw_shift.attractor : Set ℂ) = volume (hw.attractor : Set ℂ)) ∧
      ((interior (hw_shift.attractor : Set ℂ)).Nonempty ↔
        (interior (hw.attractor : Set ℂ)).Nonempty) ∧
      (SatisfiesOSC (digitTileIFS lam (fun i : ι ↦ d i - c)) ↔
        SatisfiesOSC (digitTileIFS lam d)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set hw := isHyperbolicIFS_digitTileIFS hlam d
  set hw_shift := isHyperbolicIFS_digitTileIFS hlam (fun i : ι ↦ d i - c)
  set shift : ℂ := -((lam - 1)⁻¹ * c)
  have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hlam).ne'
  have hlam_sub0 : lam - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h, norm_one] at hlam
    exact (lt_irrefl (1 : ℝ)) hlam
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight shift
  have hconj : ∀ (i : ι) (u : ℂ),
      digitTileIFS lam (fun j : ι ↦ d j - c) i u = e (digitTileIFS lam d i (e.symm u)) := by
    intro i u
    change lam⁻¹ * (u + (d i - c)) = lam⁻¹ * ((u - shift) + d i) + shift
    have hshift : lam * shift - shift = -c := by
      calc lam * (-((lam - 1)⁻¹ * c)) - (-((lam - 1)⁻¹ * c))
          = -(((lam - 1) * (lam - 1)⁻¹) * c) := by ring
        _ = -c := by rw [mul_inv_cancel₀ hlam_sub0, one_mul]
    have h1 : lam⁻¹ * (lam * shift) = shift := inv_mul_cancel_left₀ hlam0 shift
    calc lam⁻¹ * (u + (d i - c))
        = lam⁻¹ * (u + d i + (lam * shift - shift)) := by rw [hshift]; ring
      _ = lam⁻¹ * ((u - shift) + d i) + lam⁻¹ * (lam * shift) := by ring
      _ = lam⁻¹ * ((u - shift) + d i) + shift := by rw [h1]
  have hmap_eq : hw.attractor.map e e.continuous = hw_shift.attractor :=
    map_homeomorph_attractor_eq e (iUnion_image_attractor hw) hconj hw_shift
  have hset_eq : (hw_shift.attractor : Set ℂ) = e '' (hw.attractor : Set ℂ) := by
    rw [← hmap_eq, NonemptyCompacts.coe_map]
  have hvol_eq : volume (hw_shift.attractor : Set ℂ) = volume (hw.attractor : Set ℂ) := by
    rw [hset_eq]
    have hpre : e ⁻¹' (e '' (hw.attractor : Set ℂ)) = (hw.attractor : Set ℂ) :=
      Set.preimage_image_eq _ e.injective
    have hmp : volume (e ⁻¹' (e '' (hw.attractor : Set ℂ))) =
        volume (e '' (hw.attractor : Set ℂ)) :=
      measure_preimage_add_right volume shift (e '' (hw.attractor : Set ℂ))
    exact hmp.symm.trans (congr_arg volume hpre)
  have hint_iff : (interior (hw_shift.attractor : Set ℂ)).Nonempty ↔
      (interior (hw.attractor : Set ℂ)).Nonempty := by
    rw [hset_eq, ← e.image_interior (hw.attractor : Set ℂ)]
    exact Set.image_nonempty
  have hosc_trans : ∀ (t₁ t₂ : ι → ℂ) (s : ℂ),
      (∀ (i : ι) (u : ℂ),
        digitTileIFS lam t₂ i u = digitTileIFS lam t₁ i (u - s) + s) →
      SatisfiesOSC (digitTileIFS lam t₁) → SatisfiesOSC (digitTileIFS lam t₂) := by
    intro t₁ t₂ s hrel ⟨U, hU_open, hU_bdd, hU_ne, hU_maps, hU_disj⟩
    let es : ℂ ≃ₜ ℂ := Homeomorph.addRight s
    have hbdd_es : Bornology.IsBounded (es '' U) := by
      have hlip : LipschitzWith 1 (es : ℂ → ℂ) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by simp [es, Homeomorph.coe_addRight]
      exact hlip.isBounded_image hU_bdd
    have himg_eq : ∀ i : ι,
        digitTileIFS lam t₂ i '' (es '' U) = es '' (digitTileIFS lam t₁ i '' U) := fun i ↦ by
      ext w
      simp only [mem_image, es, Homeomorph.coe_addRight]
      constructor
      · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩
        refine ⟨digitTileIFS lam t₁ i u, ⟨u, huU, rfl⟩, ?_⟩
        have := hrel i (u + s)
        simpa [add_sub_cancel_right] using this.symm
      · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩
        refine ⟨u + s, ⟨u, huU, rfl⟩, ?_⟩
        have := hrel i (u + s)
        simpa [add_sub_cancel_right] using this
    refine ⟨es '' U, es.isOpenMap U hU_open, hbdd_es, hU_ne.image es,
      fun i ↦ by rw [himg_eq i]; exact image_mono (hU_maps i),
      fun i j hij ↦ ?_⟩
    dsimp only
    rw [himg_eq i, himg_eq j]
    exact Set.disjoint_image_of_injective es.injective (hU_disj hij)
  refine ⟨hset_eq, hvol_eq, hint_iff, ⟨?_, ?_⟩⟩
  · refine hosc_trans (fun i ↦ d i - c) d (-shift) (fun i u ↦ ?_)
    have := hconj i (u - -shift)
    change digitTileIFS lam (fun j ↦ d j - c) i (u - -shift) =
      digitTileIFS lam d i ((u - -shift) - shift) + shift at this
    have hu : (u - -shift) - shift = u := by ring
    rw [hu] at this
    linear_combination -this
  · exact hosc_trans d (fun i ↦ d i - c) shift hconj

/-- Under `Papers.arxiv_2604_05010.IsDiscreteSubringCRS L lam d` and any uniform shift $c \in
\mathbb{C}$, the
shifted digit-tile IFS `digitTileIFS lam (fun i ↦ d i - c)` has compact attractor $K_c$ with
nonempty interior, strictly positive Lebesgue area, `SatisfiesOSC`, and normalized restricted
Lebesgue probability measure satisfying the equal-weight self-similar fixed-point equation. -/
theorem crs_shifted_attractor_properties {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) (c : ℂ) :
    have : Nonempty ι := hcrs.nonempty
    let hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm (fun i : ι ↦ d i - c)
    let K : Set ℂ := (hw.attractor : Set ℂ)
    (interior K).Nonempty ∧
      0 < volume K ∧
      SatisfiesOSC (digitTileIFS lam (fun i : ι ↦ d i - c)) ∧
      IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) ∧
      ((volume K)⁻¹ • volume.restrict K =
        ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
          ((volume K)⁻¹ • volume.restrict K).map (digitTileIFS lam (fun j : ι ↦ d j - c) i)) := by
  have : Nonempty ι := hcrs.nonempty
  obtain ⟨hint₀, hvol₀⟩ := nonempty_interior_and_volume_pos_of_crs hcrs
  have hosc₀ := satisfiesOSC_digitTileIFS_of_crs hcrs
  obtain ⟨_, hvol_eq, hint_iff, hosc_iff⟩ :=
    attractor_digitTileIFS_sub_const hcrs.one_lt_norm d c
  set hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm (fun i : ι ↦ d i - c)
  set K : Set ℂ := (hw.attractor : Set ℂ)
  have hvol_pos : 0 < volume K := hvol_eq.symm ▸ hvol₀
  have hlam0 : lam ≠ 0 := hcrs.lam_ne_zero
  have hN_eq : ‖lam‖ ^ 2 = (Fintype.card ι : ℝ) := hcrs.2.2.2.2.1
  have hf_vol : ∀ (i : ι) (E : Set ℂ),
      volume (digitTileIFS lam (fun j : ι ↦ d j - c) i '' E) =
        (Fintype.card ι : ℝ≥0∞)⁻¹ * volume E := by
    intro i E
    have hsim : digitTileIFS lam (fun j : ι ↦ d j - c) i =
        fun z : ℂ ↦ lam⁻¹ * (1 * z + (d i - c)) := by
      ext z; simp [digitTileIFS_apply]
    rw [hsim, volume_image_complexSimilarity (inv_ne_zero hlam0) norm_one E]
    congr 1
    rw [norm_inv, inv_pow, hN_eq, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast]
  exact ⟨hint_iff.mpr hint₀, hvol_pos, hosc_iff.mpr hosc₀,
    isProbabilityMeasure_normalizedVolume hw.attractor.isCompact hvol_pos,
    normalizedVolume_eq_sum_map hw.continuous hf_vol hw.attractor.isCompact
      (iUnion_image_attractor hw).symm⟩

end DiscreteSubringDigitTiles

section QuadraticAndGaussianCRS

open MeasureTheory Set TopologicalSpace Complex
open scoped ComplexConjugate

private lemma int_eq_zero_of_abs_cast_lt_one {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  rw [abs_lt] at h
  have h1 : (-1 : ℤ) < m := by exact_mod_cast h.1
  have h2 : m < (1 : ℤ) := by exact_mod_cast h.2
  omega

/-- Non-real quadratic expansion root $\lambda_{N, \ell} := \frac{\ell + i \sqrt{4 N - \ell^2}}{2}
\in \mathbb{C}$ of the characteristic polynomial $x^2 - \ell x + N = 0$ (with $\ell^2 < 4 N$). -/
@[expose]
noncomputable def quadTileRoot (N : ℕ) (ℓ : ℤ) : ℂ :=
  ((ℓ : ℝ) / 2 : ℂ) + (Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 : ℂ) * Complex.I

/-- Definitional equality for `Papers.arxiv_2604_05010.quadTileRoot`. -/
lemma quadTileRoot_def (N : ℕ) (ℓ : ℤ) :
    quadTileRoot N ℓ =
      ((ℓ : ℝ) / 2 : ℂ) + (Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 : ℂ) * Complex.I :=
  rfl

/-- Real and imaginary parts, quadratic identity $\lambda^2 - \ell \lambda + N = 0$, and squared
modulus $\|\lambda\|^2 = N$ of `Papers.arxiv_2604_05010.quadTileRoot` when $\ell^2 < 4 N$. -/
theorem quadTileRoot_properties {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    let lam := quadTileRoot N ℓ
    lam.re = (ℓ : ℝ) / 2 ∧
      lam.im = Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 ∧
      0 < lam.im ∧
      lam ^ 2 - (ℓ : ℂ) * lam + (N : ℂ) = 0 ∧
      ‖lam‖ ^ 2 = (N : ℝ) := by
  have hpos : 0 < 4 * (N : ℝ) - (ℓ : ℝ) ^ 2 := by
    have : ((ℓ : ℝ) ^ 2) < 4 * (N : ℝ) := by exact_mod_cast hdisc
    linarith
  have hre : (quadTileRoot N ℓ).re = (ℓ : ℝ) / 2 := by simp [quadTileRoot]
  have him : (quadTileRoot N ℓ).im = Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 := by
    simp [quadTileRoot]
  have him_pos : 0 < (quadTileRoot N ℓ).im := by
    rw [him]
    exact half_pos (Real.sqrt_pos.mpr hpos)
  have hsq : Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) *
      Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) = 4 * (N : ℝ) - (ℓ : ℝ) ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hnorm : ‖quadTileRoot N ℓ‖ ^ 2 = (N : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    calc (ℓ : ℝ) / 2 * ((ℓ : ℝ) / 2) +
          Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2 *
            (Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) / 2)
        = ((ℓ : ℝ) ^ 2 + Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2) *
            Real.sqrt (4 * (N : ℝ) - (ℓ : ℝ) ^ 2)) / 4 := by ring
      _ = (N : ℝ) := by rw [hsq]; ring
  have hquad : (quadTileRoot N ℓ) ^ 2 - (ℓ : ℂ) * quadTileRoot N ℓ + (N : ℂ) = 0 := by
    apply Complex.ext
    · rw [pow_two]
      simp only [sub_re, add_re, mul_re, intCast_re, intCast_im, natCast_re, zero_re, hre, him]
      linear_combination -hsq / 4
    · rw [pow_two]
      simp only [sub_im, add_im, mul_im, intCast_re, intCast_im, natCast_im, zero_im, hre, him]
      ring
  exact ⟨hre, him, him_pos, hquad, hnorm⟩

/-- The quadratic integer subring $\mathbb{Z}[\lambda_{N, \ell}] \subseteq \mathbb{C}$ generated by
`Papers.arxiv_2604_05010.quadTileRoot N ℓ`. -/
@[expose]
noncomputable def quadTileSubring (N : ℕ) (ℓ : ℤ) : Subring ℂ :=
  (Algebra.adjoin ℤ ({quadTileRoot N ℓ} : Set ℂ)).toSubring

/-- Definitional equality for `Papers.arxiv_2604_05010.quadTileSubring`. -/
lemma quadTileSubring_def (N : ℕ) (ℓ : ℤ) :
    quadTileSubring N ℓ = (Algebra.adjoin ℤ ({quadTileRoot N ℓ} : Set ℂ)).toSubring :=
  rfl

/-- Rank-$2$ $\mathbb{Z}$-basis characterization of `Papers.arxiv_2604_05010.quadTileSubring`:
when
$\ell^2 < 4 N$, an element $x \in \mathbb{C}$ belongs to $\mathbb{Z}[\lambda_{N, \ell}]$ if and only
if $x = a + b \lambda_{N, \ell}$ for some $a, b \in \mathbb{Z}$ (and $(a, b)$ is unique). -/
theorem mem_quadTileSubring_iff {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) (x : ℂ) :
    x ∈ quadTileSubring N ℓ ↔ ∃ a b : ℤ, x = (a : ℂ) + (b : ℂ) * quadTileRoot N ℓ := by
  obtain ⟨_, _, _, hquad, _⟩ := quadTileRoot_properties hdisc
  have hlam_sq : quadTileRoot N ℓ * quadTileRoot N ℓ = -(N : ℂ) + (ℓ : ℂ) * quadTileRoot N ℓ := by
    linear_combination hquad
  constructor
  · intro hx
    rw [quadTileSubring_def, Subalgebra.mem_toSubring] at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨0, 1, by simp⟩
    · intro r
      exact ⟨r, 0, by simp⟩
    · rintro y z _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    · rintro y z _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ * a₂ - b₁ * b₂ * (N : ℤ), a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * ℓ, ?_⟩
      push_cast
      linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hlam_sq
  · rintro ⟨a, b, rfl⟩
    have hlam_mem : quadTileRoot N ℓ ∈ quadTileSubring N ℓ := by
      rw [quadTileSubring_def, Subalgebra.mem_toSubring]
      exact Algebra.self_mem_adjoin_singleton ℤ (quadTileRoot N ℓ)
    exact (quadTileSubring N ℓ).add_mem (intCast_mem (quadTileSubring N ℓ) a)
      ((quadTileSubring N ℓ).mul_mem (intCast_mem (quadTileSubring N ℓ) b) hlam_mem)

private lemma eq_of_quadTileSubring_rep {N : ℕ} {ℓ : ℤ} (hdisc : ℓ ^ 2 < 4 * (N : ℤ))
    {a₁ b₁ a₂ b₂ : ℤ}
    (heq : (a₁ : ℂ) + (b₁ : ℂ) * quadTileRoot N ℓ = (a₂ : ℂ) + (b₂ : ℂ) * quadTileRoot N ℓ) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, _, him_pos, _, _⟩ := quadTileRoot_properties hdisc
  have him_eq := congr_arg Complex.im heq
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_add] at him_eq
  have hb_real : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ him_pos.ne' him_eq
  have hb : b₁ = b₂ := Int.cast_injective hb_real
  subst hb
  have ha_eq : (a₁ : ℂ) = (a₂ : ℂ) := add_right_cancel heq
  exact ⟨Int.cast_injective ha_eq, rfl⟩

/-- **Canonical CRS Theorem for Quadratic Root Rings**:
for every $N \ge 2$ and $\ell \in \mathbb{Z}$ with $\ell^2 < 4 N$, the standard integer digits
$d_k = k$ ($k \in \mathrm{Fin}\,N$) form a `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over
$\mathbb{Z}[\lambda_{N, \ell}]$ for $\lambda_{N, \ell}$. -/
theorem isDiscreteSubringCRS_quadTileSubring {N : ℕ} (hN : 2 ≤ N) {ℓ : ℤ}
    (hdisc : ℓ ^ 2 < 4 * (N : ℤ)) :
    IsDiscreteSubringCRS (quadTileSubring N ℓ) (quadTileRoot N ℓ)
      (fun k : Fin N ↦ ((k : ℕ) : ℂ)) := by
  set L := quadTileSubring N ℓ
  set lam := quadTileRoot N ℓ
  obtain ⟨_, _, him_pos, hquad, hnorm⟩ := quadTileRoot_properties hdisc
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by omega
  have hdisc_L : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
    let δ : ℝ := min (1 / 2) (lam.im / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos him_pos)
    refine ⟨Metric.ball (0 : ℂ) δ, Metric.isOpen_ball, ?_⟩
    ext ⟨x, hxL⟩
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_singleton_iff, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    refine ⟨fun hlt ↦ ?_, fun hx0 ↦ by rw [hx0, norm_zero]; exact hδ⟩
    rcases (mem_quadTileSubring_iff hdisc x).mp hxL with ⟨a, b, rfl⟩
    have him_lt : |(b : ℝ) * lam.im| < lam.im / 2 := by
      have h1 : |((a : ℂ) + (b : ℂ) * lam).im| ≤ ‖(a : ℂ) + (b : ℂ) * lam‖ :=
        Complex.abs_im_le_norm _
      have h2 : ((a : ℂ) + (b : ℂ) * lam).im = (b : ℝ) * lam.im := by simp
      rw [← h2]
      exact h1.trans_lt (hlt.trans_le (min_le_right _ _))
    rw [abs_mul, abs_of_pos him_pos] at him_lt
    have hb0 : b = 0 := int_eq_zero_of_abs_cast_lt_one
      ((mul_lt_mul_iff_left₀ him_pos).mp
        (show |(b : ℝ)| * lam.im < (1 : ℝ) * lam.im by linarith))
    subst hb0
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast] at hlt ⊢
    have ha0 : a = 0 :=
      int_eq_zero_of_abs_cast_lt_one ((hlt.trans_le (min_le_left _ _)).trans (by norm_num))
    simp [ha0]
  have hcobdd : ∃ R_cov : ℝ, 0 ≤ R_cov ∧ ∀ z : ℂ, ∃ q ∈ L, ‖z - q‖ ≤ R_cov := by
    refine ⟨(1 + ‖lam‖) / 2, by positivity, fun z ↦ ?_⟩
    let b : ℤ := round (z.im / lam.im)
    let a : ℤ := round ((z - (b : ℂ) * lam).re)
    let q : ℂ := (a : ℂ) + (b : ℂ) * lam
    have hqL : q ∈ L := (mem_quadTileSubring_iff hdisc q).mpr ⟨a, b, rfl⟩
    refine ⟨q, hqL, ?_⟩
    have hdiff_im : (z - q).im = (z.im / lam.im - (b : ℝ)) * lam.im := by
      have hq_im : (z - q).im = z.im - (b : ℝ) * lam.im := by simp [q]
      rw [hq_im, sub_mul, div_mul_cancel₀ _ him_pos.ne']
    have hdiff_re : (z - q).re = (z - (b : ℂ) * lam).re - (a : ℝ) := by
      simp [q]
      ring
    have him_le : |(z - q).im| ≤ lam.im / 2 := by
      rw [hdiff_im, abs_mul, abs_of_pos him_pos]
      have hround := abs_sub_round (z.im / lam.im)
      nlinarith
    have hre_le : |(z - q).re| ≤ 1 / 2 := by
      rw [hdiff_re]
      exact abs_sub_round _
    have hnorm_le : ‖z - q‖ ≤ |(z - q).re| + |(z - q).im| := Complex.norm_le_abs_re_add_abs_im _
    have him_le_norm : lam.im ≤ ‖lam‖ := (le_abs_self _).trans (Complex.abs_im_le_norm lam)
    linarith
  have hmul_lam : ∀ c d_int : ℤ,
      lam * ((c : ℂ) + (d_int : ℂ) * lam) =
        ((-d_int * (N : ℤ) : ℤ) : ℂ) + ((c + d_int * ℓ : ℤ) : ℂ) * lam := fun c d_int ↦ by
    push_cast
    linear_combination (d_int : ℂ) * hquad
  have hlamL : lam ∈ L := (mem_quadTileSubring_iff hdisc lam).mpr ⟨0, 1, by simp [lam]⟩
  refine ⟨hdisc_L, hcobdd, by simpa using hN, hlamL,
    by simpa using hnorm,
    fun k ↦ natCast_mem L (k : ℕ), ?_, ?_⟩
  · intro i j ⟨q, hqL, hdiff⟩
    rcases (mem_quadTileSubring_iff hdisc q).mp hqL with ⟨c, d_int, rfl⟩
    rw [hmul_lam] at hdiff
    have hlhs : (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) =
        (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * lam := by push_cast; ring
    rw [hlhs] at hdiff
    obtain ⟨ha_eq, _⟩ := eq_of_quadTileSubring_rep hdisc hdiff
    have hd_div : (N : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := ⟨-d_int, by linarith⟩
    have hi_lt : (i : ℕ) < N := i.isLt
    have hj_lt : (j : ℕ) < N := j.isLt
    have hij_abs : |(i : ℤ) - (j : ℤ)| < (N : ℤ) := by
      rw [abs_lt]
      omega
    have hij0 : (i : ℤ) - (j : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hd_div hij_abs
    exact Fin.ext (by omega)
  · intro x hxL
    rcases (mem_quadTileSubring_iff hdisc x).mp hxL with ⟨a, b, rfl⟩
    let r_nat : ℕ := (a % (N : ℤ)).toNat
    have hr_nonneg : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a (by omega)
    have hr_lt_int : a % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos a hN_pos_int
    have hr_lt : r_nat < N := by
      have : (r_nat : ℤ) = a % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
      omega
    let q_div : ℤ := a / (N : ℤ)
    let d_int : ℤ := -q_div
    let c : ℤ := b - d_int * ℓ
    refine ⟨⟨r_nat, hr_lt⟩, (c : ℂ) + (d_int : ℂ) * lam,
      (mem_quadTileSubring_iff hdisc _).mpr ⟨c, d_int, rfl⟩, ?_⟩
    rw [hmul_lam]
    have ha_div : (N : ℤ) * q_div + (r_nat : ℤ) = a := by
      have h1 : (r_nat : ℤ) = a % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
      rw [h1]
      exact Int.mul_ediv_add_emod a (N : ℤ)
    have hcoeff_a : a - (r_nat : ℤ) = -d_int * (N : ℤ) := by
      dsimp [d_int]
      linarith
    have hcoeff_b : b = c + d_int * ℓ := by dsimp [c]; ring
    calc ((a : ℂ) + (b : ℂ) * lam) - ((r_nat : ℕ) : ℂ)
        = (((a - (r_nat : ℤ) : ℤ)) : ℂ) + (b : ℂ) * lam := by push_cast; ring
      _ = ((-d_int * (N : ℤ) : ℤ) : ℂ) + ((c + d_int * ℓ : ℤ) : ℂ) * lam := by
        rw [hcoeff_a, ← hcoeff_b]

/-- The subring $\mathbb{Z}[i] \subseteq \mathbb{C}$ of Gaussian integers (embedded as the range of
`GaussianInt.toComplex`). -/
@[expose]
noncomputable def gaussSubring : Subring ℂ :=
  GaussianInt.toComplex.range

/-- Definitional equality for `Papers.arxiv_2604_05010.gaussSubring`. -/
lemma gaussSubring_def : gaussSubring = GaussianInt.toComplex.range :=
  rfl

/-- Membership characterization for `Papers.arxiv_2604_05010.gaussSubring`: $z \in \mathbb{Z}[i]$
iff
$z = a + b i$ for some $a, b \in \mathbb{Z}$. -/
theorem mem_gaussSubring_iff (z : ℂ) :
    z ∈ gaussSubring ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [gaussSubring_def, RingHom.mem_range]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.re, g.im, by rw [← hg]; exact GaussianInt.toComplex_def g⟩,
    fun ⟨a, b, hz⟩ ↦ ⟨⟨a, b⟩, by rw [hz]; exact GaussianInt.toComplex_def' a b⟩⟩

private lemma discrete_and_cobounded_gaussSubring :
    DiscreteTopology gaussSubring ∧
      (∃ R_cov : ℝ, 0 ≤ R_cov ∧ ∀ z : ℂ, ∃ q ∈ gaussSubring, ‖z - q‖ ≤ R_cov) := by
  constructor
  · rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
    refine ⟨Metric.ball (0 : ℂ) (1 / 2), Metric.isOpen_ball, ?_⟩
    ext ⟨x, hx⟩
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_singleton_iff, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    refine ⟨fun hlt ↦ ?_, fun hx0 ↦ by rw [hx0, norm_zero]; norm_num⟩
    rcases (mem_gaussSubring_iff x).mp hx with ⟨a, b, rfl⟩
    have hre : |(a : ℝ)| < 1 := by
      have h1 : |((a : ℂ) + (b : ℂ) * Complex.I).re| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ :=
        Complex.abs_re_le_norm _
      have h2 : ((a : ℂ) + (b : ℂ) * Complex.I).re = (a : ℝ) := by simp
      rw [← h2]
      exact h1.trans_lt (hlt.trans (by norm_num))
    have him : |(b : ℝ)| < 1 := by
      have h1 : |((a : ℂ) + (b : ℂ) * Complex.I).im| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ :=
        Complex.abs_im_le_norm _
      have h2 : ((a : ℂ) + (b : ℂ) * Complex.I).im = (b : ℝ) := by simp
      rw [← h2]
      exact h1.trans_lt (hlt.trans (by norm_num))
    have ha0 : a = 0 := int_eq_zero_of_abs_cast_lt_one hre
    have hb0 : b = 0 := int_eq_zero_of_abs_cast_lt_one him
    simp [ha0, hb0]
  · refine ⟨1, zero_le_one, fun z ↦ ?_⟩
    let a : ℤ := round z.re
    let b : ℤ := round z.im
    refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, (mem_gaussSubring_iff _).mpr ⟨a, b, rfl⟩, ?_⟩
    have hre : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| ≤ 1 / 2 := by
      simpa using abs_sub_round z.re
    have him : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| ≤ 1 / 2 := by
      simpa using abs_sub_round z.im
    have hle := Complex.norm_le_abs_re_add_abs_im (z - ((a : ℂ) + (b : ℂ) * Complex.I))
    linarith

/-- **Canonical CRS Theorem for Primitive Gaussian Bases**:
let $\lambda = p + q i \in \mathbb{Z}[i]$ with $N := p^2 + q^2 \ge 2$ and $\gcd(|p|, |q|) = 1$.
Then the standard integer digits $d_k = k$ ($k \in \mathrm{Fin}\,N$) form a
`Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over `Papers.arxiv_2604_05010.gaussSubring`
($\mathbb{Z}[i]$). -/
theorem isDiscreteSubringCRS_gaussSubring_primitive {p q : ℤ} {N : ℕ}
    (hN_eq : p ^ 2 + q ^ 2 = (N : ℤ)) (hN : 2 ≤ N)
    (hcop : Nat.Coprime p.natAbs q.natAbs) :
    IsDiscreteSubringCRS gaussSubring ((p : ℂ) + (q : ℂ) * Complex.I)
      (fun k : Fin N ↦ ((k : ℕ) : ℂ)) := by
  obtain ⟨hdisc_G, hcobdd_G⟩ := discrete_and_cobounded_gaussSubring
  set lam : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hnorm_lam : ‖lam‖ ^ 2 = (N : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : lam.re = (p : ℝ) := by simp [lam]
    have him : lam.im = (q : ℝ) := by simp [lam]
    rw [hre, him]
    have hcast : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (N : ℝ) := by exact_mod_cast hN_eq
    linarith
  have hbezout : ∃ u v : ℤ, u * p + v * q = 1 := by
    have hgcd := Int.gcd_eq_gcd_ab p q
    have hgcd1 : Int.gcd p q = 1 := hcop
    rw [hgcd1, Nat.cast_one] at hgcd
    exact ⟨Int.gcdA p q, Int.gcdB p q, by linear_combination -hgcd⟩
  obtain ⟨u, v, huv⟩ := hbezout
  have hmul_gauss : ∀ c d_int : ℤ,
      lam * ((c : ℂ) + (d_int : ℂ) * Complex.I) =
        ((p * c - q * d_int : ℤ) : ℂ) + ((q * c + p * d_int : ℤ) : ℂ) * Complex.I := by
    intro c d_int
    simp only [lam]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (q : ℂ) * (d_int : ℂ) * hI2
  refine ⟨hdisc_G, hcobdd_G, by simpa using hN,
    (mem_gaussSubring_iff lam).mpr ⟨p, q, rfl⟩,
    by simpa using hnorm_lam,
    fun k ↦ natCast_mem gaussSubring (k : ℕ), ?_, ?_⟩
  · intro i j ⟨g, hgG, hdiff⟩
    rcases (mem_gaussSubring_iff g).mp hgG with ⟨c, d_int, rfl⟩
    rw [hmul_gauss] at hdiff
    have hre_eq : ((i : ℝ) - (j : ℝ)) = ((p * c - q * d_int : ℤ) : ℝ) := by
      simpa using congr_arg Complex.re hdiff
    have him_eq : (0 : ℝ) = ((q * c + p * d_int : ℤ) : ℝ) := by
      simpa using congr_arg Complex.im hdiff
    have hre_int : (i : ℤ) - (j : ℤ) = p * c - q * d_int := by exact_mod_cast hre_eq
    have him_int : (0 : ℤ) = q * c + p * d_int := by exact_mod_cast him_eq
    have hp_ij : p * ((i : ℤ) - (j : ℤ)) = (N : ℤ) * c := by
      calc p * ((i : ℤ) - (j : ℤ))
          = (p ^ 2 + q ^ 2) * c - q * (q * c + p * d_int) := by rw [hre_int]; ring
        _ = (N : ℤ) * c := by rw [hN_eq, ← him_int]; ring
    have hq_ij : -q * ((i : ℤ) - (j : ℤ)) = (N : ℤ) * d_int := by
      calc -q * ((i : ℤ) - (j : ℤ))
          = (p ^ 2 + q ^ 2) * d_int - p * (q * c + p * d_int) := by rw [hre_int]; ring
        _ = (N : ℤ) * d_int := by rw [hN_eq, ← him_int]; ring
    have hdiv : (i : ℤ) - (j : ℤ) = (N : ℤ) * (u * c - v * d_int) := by
      calc (i : ℤ) - (j : ℤ)
          = (u * p + v * q) * ((i : ℤ) - (j : ℤ)) := by rw [huv, one_mul]
        _ = u * (p * ((i : ℤ) - (j : ℤ))) - v * (-q * ((i : ℤ) - (j : ℤ))) := by ring
        _ = (N : ℤ) * (u * c - v * d_int) := by rw [hp_ij, hq_ij]; ring
    have hdvd : (N : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := ⟨u * c - v * d_int, hdiv⟩
    have hi_lt : (i : ℕ) < N := i.isLt
    have hj_lt : (j : ℕ) < N := j.isLt
    have habs : |(i : ℤ) - (j : ℤ)| < (N : ℤ) := by rw [abs_lt]; omega
    have hij0 : (i : ℤ) - (j : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    exact Fin.ext (by omega)
  · intro x hxG
    rcases (mem_gaussSubring_iff x).mp hxG with ⟨a, b, rfl⟩
    let s_I : ℤ := q * u - p * v
    let M : ℤ := a + b * s_I
    have hN_pos_int : (0 : ℤ) < (N : ℤ) := by omega
    let r_nat : ℕ := (M % (N : ℤ)).toNat
    have hr_nn : 0 ≤ M % (N : ℤ) := Int.emod_nonneg M (by omega)
    have hr_lt_int : M % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos M hN_pos_int
    have hr_lt : r_nat < N := by
      have : (r_nat : ℤ) = M % (N : ℤ) := Int.toNat_of_nonneg hr_nn
      omega
    let q_div : ℤ := M / (N : ℤ)
    let c : ℤ := b * v + q_div * p
    let d_int : ℤ := b * u - q_div * q
    refine ⟨⟨r_nat, hr_lt⟩, (c : ℂ) + (d_int : ℂ) * Complex.I,
      (mem_gaussSubring_iff _).mpr ⟨c, d_int, rfl⟩, ?_⟩
    rw [hmul_gauss]
    have hM_div : (N : ℤ) * q_div + (r_nat : ℤ) = M := by
      have h1 : (r_nat : ℤ) = M % (N : ℤ) := Int.toNat_of_nonneg hr_nn
      rw [h1]
      exact Int.mul_ediv_add_emod M (N : ℤ)
    have hre_id : a - (r_nat : ℤ) = p * c - q * d_int := by
      calc a - (r_nat : ℤ)
          = M - b * s_I - (r_nat : ℤ) := by dsimp [M]; ring
        _ = (N : ℤ) * q_div - b * (q * u - p * v) := by dsimp [s_I]; linarith
        _ = (p ^ 2 + q ^ 2) * q_div - b * (q * u - p * v) := by rw [hN_eq]
        _ = p * c - q * d_int := by dsimp [c, d_int]; ring
    have him_id : b = q * c + p * d_int := by
      calc b = b * (u * p + v * q) := by rw [huv, mul_one]
        _ = q * c + p * d_int := by dsimp [c, d_int]; ring
    calc ((a : ℂ) + (b : ℂ) * Complex.I) - ((r_nat : ℕ) : ℂ)
        = ((a - (r_nat : ℤ) : ℤ) : ℂ) + (b : ℂ) * Complex.I := by push_cast; ring
      _ = ((p * c - q * d_int : ℤ) : ℂ) + ((q * c + p * d_int : ℤ) : ℂ) * Complex.I := by
        rw [hre_id, ← him_id]

/-- **Canonical CRS for Base $\lambda = 2$ over $\mathbb{Z}[i]$**:
the four Gaussian digits $\{0, 1, i, 1 + i\}$ indexed by `Fin 2 × Fin 2` form a
`Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over `Papers.arxiv_2604_05010.gaussSubring` for
$\lambda = 2$. -/
theorem isDiscreteSubringCRS_gaussSubring_two :
    IsDiscreteSubringCRS gaussSubring (2 : ℂ)
      (fun k : Fin 2 × Fin 2 ↦ ((k.1 : ℕ) : ℂ) + ((k.2 : ℕ) : ℂ) * Complex.I) := by
  obtain ⟨hdisc_G, hcobdd_G⟩ := discrete_and_cobounded_gaussSubring
  refine ⟨hdisc_G, hcobdd_G, by decide, (mem_gaussSubring_iff 2).mpr ⟨2, 0, by norm_num⟩,
    by simp; norm_num, fun k ↦ (mem_gaussSubring_iff _).mpr ⟨k.1, k.2, by push_cast; rfl⟩,
    ?_, ?_⟩
  · intro i j ⟨g, hgG, hdiff⟩
    rcases (mem_gaussSubring_iff g).mp hgG with ⟨c, d_int, rfl⟩
    have hre_eq : ((i.1 : ℕ) : ℝ) - ((j.1 : ℕ) : ℝ) = 2 * (c : ℝ) := by
      simpa using congr_arg Complex.re hdiff
    have him_eq : ((i.2 : ℕ) : ℝ) - ((j.2 : ℕ) : ℝ) = 2 * (d_int : ℝ) := by
      simpa using congr_arg Complex.im hdiff
    have h1 : ((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ) = 2 * c := by exact_mod_cast hre_eq
    have h2 : ((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ) = 2 * d_int := by exact_mod_cast him_eq
    have hi1 := i.1.isLt; have hj1 := j.1.isLt
    have hi2 := i.2.isLt; have hj2 := j.2.isLt
    ext <;> omega
  · intro x hxG
    rcases (mem_gaussSubring_iff x).mp hxG with ⟨a, b, rfl⟩
    let r₁ : ℕ := (a % 2).toNat
    let r₂ : ℕ := (b % 2).toNat
    have hr₁_nn : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
    have hr₂_nn : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
    have hr₁_lt : r₁ < 2 := by
      have hlt : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
      have : (r₁ : ℤ) = a % 2 := Int.toNat_of_nonneg hr₁_nn
      omega
    have hr₂_lt : r₂ < 2 := by
      have hlt : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
      have : (r₂ : ℤ) = b % 2 := Int.toNat_of_nonneg hr₂_nn
      omega
    refine ⟨(⟨r₁, hr₁_lt⟩, ⟨r₂, hr₂_lt⟩), ((a / 2 : ℤ) : ℂ) + ((b / 2 : ℤ) : ℂ) * Complex.I,
      (mem_gaussSubring_iff _).mpr ⟨a / 2, b / 2, rfl⟩, ?_⟩
    have ha : 2 * (a / 2) + (r₁ : ℤ) = a := by
      rw [Int.toNat_of_nonneg hr₁_nn]; exact Int.mul_ediv_add_emod a 2
    have hb : 2 * (b / 2) + (r₂ : ℤ) = b := by
      rw [Int.toNat_of_nonneg hr₂_nn]; exact Int.mul_ediv_add_emod b 2
    have ha' : (a : ℂ) - ((r₁ : ℕ) : ℂ) = 2 * ((a / 2 : ℤ) : ℂ) := by
      exact_mod_cast (show a - (r₁ : ℤ) = 2 * (a / 2) by linarith)
    have hb' : (b : ℂ) - ((r₂ : ℕ) : ℂ) = 2 * ((b / 2 : ℤ) : ℂ) := by
      exact_mod_cast (show b - (r₂ : ℤ) = 2 * (b / 2) by linarith)
    linear_combination ha' + hb' * Complex.I

/-- Positive existential witness for `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` (Twin Dragon
base
$\lambda = 1 + i$ with digits $\{0, 1\}$ over $\mathbb{Z}[i]$). -/
theorem exists_isDiscreteSubringCRS :
    ∃ (L : Subring ℂ) (lam : ℂ) (d : Fin 2 → ℂ), IsDiscreteSubringCRS L lam d :=
  ⟨gaussSubring, 1 + Complex.I, fun k : Fin 2 ↦ ((k : ℕ) : ℂ), by
    simpa using isDiscreteSubringCRS_gaussSubring_primitive (p := 1) (q := 1) (N := 2)
      (by decide) (by decide) (by decide)⟩

/-- Negative existential witness for `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` (duplicate
digits fail coset
injectivity). -/
theorem exists_not_isDiscreteSubringCRS :
    ∃ (L : Subring ℂ) (lam : ℂ) (d : Fin 2 → ℂ), ¬ IsDiscreteSubringCRS L lam d := by
  refine ⟨gaussSubring, 1 + Complex.I, fun _ ↦ 0, fun h ↦ ?_⟩
  have h01 : (0 : Fin 2) = 1 :=
    h.2.2.2.2.2.2.1 0 1 ⟨0, gaussSubring.zero_mem, by simp⟩
  exact Fin.zero_ne_one h01

end QuadraticAndGaussianCRS

end Papers.arxiv_2604_05010
