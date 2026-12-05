module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "By Law, Every Zero-Mean
   Risk Is the Difference of Two Equally Distributed Risks", arXiv:2607.05460 (v1),
   https://arxiv.org/abs/2607.05460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_05460.PartDecomposition

/-!
# Circle-Rotation Coupling for Zero-Mean Real Laws

Given a mean-zero Borel probability measure $\mu$ on $\mathbb{R}$ with positive and negative part
measures $\mu_+ = \mu|_{(0, \infty)}$ and $\mu_- = (-\mathrm{id})_\#(\mu|_{(-\infty, 0)})$ and
common positive first moment $a = \int x \, d\mu_+ = \int y \, d\mu_-$, we formalize the circle
rotation $R_{x, y}$ by $x$ on $[-y, x)$ and the coupling measure $\nu$ on
$\mathbb{R} \times \mathbb{R}$ defined in `arXiv:2607.05460v1`. We prove that $\nu$ is a
probability measure whose two marginals coincide and whose difference pushforward
$(u, v) \mapsto u - v$ recovers $\mu$.

## Main declarations

- `Papers.«arxiv-2607.05460».circleRotation`: rotation $R_{x, y}$ by $x$ on $[-y, x)$.
- `Papers.«arxiv-2607.05460».map_circleRotation_volume_Ico`: Lebesgue measure on $[-y, x)$ is
  preserved by $R_{x, y}$.
- `Papers.«arxiv-2607.05460».rotationFiberMeasure`: fiber measure
  $\int_{-y}^{x} \delta_{(R_{x, y} u, u)} \, du$.
- `Papers.«arxiv-2607.05460».couplingMeasure`: the coupling measure $\nu$ on $\mathbb{R}^2$.
- `Papers.«arxiv-2607.05460».isProbabilityMeasure_couplingMeasure`: $\nu$ is a probability measure.
- `Papers.«arxiv-2607.05460».fst_couplingMeasure_eq_snd`: $\nu$ has equal first and second
  marginals.
- `Papers.«arxiv-2607.05460».map_sub_couplingMeasure`: pushforward of $\nu$ under subtraction
  equals $\mu$.

## Source correspondence

- `zeromeanrisks.tex`, lines 41–56 (`arXiv:2607.05460v1`):
  definitions of $R_{x,y}, \nu$, equal marginal property, and calculation of the difference law
  $P_{X - Y} = \mu$.
-/

public section

namespace Papers.arxiv_2607_05460

open MeasureTheory Set
open scoped ENNReal

/-- Circle rotation $R_{x, y}$ by $x$ on $[-y, x)$: sends $u \in [-y, 0)$ to $u + x$ and
$u \in [0, x)$ to $u - y$. -/
noncomputable def circleRotation (x y u : ℝ) : ℝ :=
  if u < 0 then u + x else u - y

theorem circleRotation_def (x y u : ℝ) :
    circleRotation x y u = if u < 0 then u + x else u - y :=
  (rfl)

@[simp]
theorem circleRotation_of_lt_zero {x y u : ℝ} (hu : u < 0) :
    circleRotation x y u = u + x := by
  simp [circleRotation_def, hu]

@[simp]
theorem circleRotation_of_nonneg {x y u : ℝ} (hu : 0 ≤ u) :
    circleRotation x y u = u - y := by
  simp [circleRotation_def, hu]

theorem measurable_circleRotation : Measurable fun p : (ℝ × ℝ) × ℝ ↦
    circleRotation p.1.1 p.1.2 p.2 := by
  simp_rw [circleRotation_def]
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_lt measurable_snd measurable_const
  · exact measurable_snd.add (measurable_fst.comp measurable_fst)
  · exact measurable_snd.sub (measurable_snd.comp measurable_fst)

theorem measurable_circleRotation_apply (x y : ℝ) : Measurable (circleRotation x y) := by
  have h : Measurable (fun u : ℝ ↦ ((x, y), u)) := measurable_const.prodMk measurable_id
  exact measurable_circleRotation.comp h

/-- For $x, y > 0$, $R_{x, y}$ maps $[-y, x)$ into $[-y, x)$. -/
theorem circleRotation_mem_Ico {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ico (-y) x) :
    circleRotation x y u ∈ Ico (-y) x := by
  rcases hu with ⟨huy, hux⟩
  by_cases hlt : u < 0
  · rw [circleRotation_of_lt_zero hlt]
    exact ⟨by linarith, by linarith⟩
  · have h0 : 0 ≤ u := not_lt.mp hlt
    rw [circleRotation_of_nonneg h0]
    exact ⟨by linarith, by linarith⟩

/-- For $x, y > 0$, $R_{x, y}$ preserves restricted Lebesgue measure on $[-y, x)$. -/
theorem map_circleRotation_volume_Ico {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (volume.restrict (Ico (-y) x)).map (circleRotation x y) = volume.restrict (Ico (-y) x) := by
  have hdisj_src : Disjoint (Ico (-y) 0) (Ico 0 x) := by
    rw [Set.disjoint_iff]
    rintro u ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩
    linarith
  have hsplit_src :
      volume.restrict (Ico (-y) x) =
        volume.restrict (Ico (-y) 0) + volume.restrict (Ico 0 x) := by
    rw [← Measure.restrict_union hdisj_src measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have hdisj_dst : Disjoint (Ico (-y) (x - y)) (Ico (x - y) x) := by
    rw [Set.disjoint_iff]
    rintro u ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩
    linarith
  have hsplit_dst :
      volume.restrict (Ico (-y) x) =
        volume.restrict (Ico (x - y) x) + volume.restrict (Ico (-y) (x - y)) := by
    rw [add_comm, ← Measure.restrict_union hdisj_dst measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have hmap1 :
      (volume.restrict (Ico (-y) 0)).map (circleRotation x y) =
        volume.restrict (Ico (x - y) x) := by
    have hcongr :
        (volume.restrict (Ico (-y) 0)).map (circleRotation x y) =
          (volume.restrict (Ico (-y) 0)).map (fun u ↦ u + x) := by
      refine Measure.map_congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun u hu ↦ circleRotation_of_lt_zero hu.2
    rw [hcongr]
    ext s hs
    have hm : Measurable (fun u : ℝ ↦ u + x) := measurable_id.add_const x
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    have htrans :
        ((fun u : ℝ ↦ u + x) ⁻¹' s) ∩ Ico (-y) 0 =
          (fun u : ℝ ↦ u + x) ⁻¹' (s ∩ Ico (x - y) x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      exact ⟨fun ⟨hus, h1, h2⟩ ↦ ⟨hus, by linarith, by linarith⟩,
        fun ⟨hus, h1, h2⟩ ↦ ⟨hus, by linarith, by linarith⟩⟩
    rw [htrans]
    exact measure_preimage_add_right volume x (s ∩ Ico (x - y) x)
  have hmap2 :
      (volume.restrict (Ico 0 x)).map (circleRotation x y) =
        volume.restrict (Ico (-y) (x - y)) := by
    have hcongr :
        (volume.restrict (Ico 0 x)).map (circleRotation x y) =
          (volume.restrict (Ico 0 x)).map (fun u ↦ u + (-y)) := by
      refine Measure.map_congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun u hu ↦ by
        rw [circleRotation_of_nonneg hu.1, sub_eq_add_neg]
    rw [hcongr]
    ext s hs
    have hm : Measurable (fun u : ℝ ↦ u + (-y)) := measurable_id.add_const (-y)
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    have htrans :
        ((fun u : ℝ ↦ u + (-y)) ⁻¹' s) ∩ Ico 0 x =
          (fun u : ℝ ↦ u + (-y)) ⁻¹' (s ∩ Ico (-y) (x - y)) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      exact ⟨fun ⟨hus, h1, h2⟩ ↦ ⟨hus, by linarith, by linarith⟩,
        fun ⟨hus, h1, h2⟩ ↦ ⟨hus, by linarith, by linarith⟩⟩
    rw [htrans]
    exact measure_preimage_add_right volume (-y) (s ∩ Ico (-y) (x - y))
  nth_rw 1 [hsplit_src]
  rw [Measure.map_add _ _ (measurable_circleRotation_apply x y), hmap1, hmap2, ← hsplit_dst]

/-- Pushforward of restricted Lebesgue measure on $[-y, x)$ under $u \mapsto R_{x, y}(u) - u$
equals $y \delta_x + x \delta_{-y}$ when $x, y > 0$. -/
theorem map_circleRotation_sub_self_volume_Ico {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (volume.restrict (Ico (-y) x)).map (fun u ↦ circleRotation x y u - u) =
      ENNReal.ofReal y • Measure.dirac x + ENNReal.ofReal x • Measure.dirac (-y) := by
  have hmeas : Measurable fun u : ℝ ↦ circleRotation x y u - u :=
    (measurable_circleRotation_apply x y).sub measurable_id
  have hdisj : Disjoint (Ico (-y) 0) (Ico 0 x) := by
    rw [Set.disjoint_iff]
    rintro u ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩
    linarith
  have hsplit :
      volume.restrict (Ico (-y) x) =
        volume.restrict (Ico (-y) 0) + volume.restrict (Ico 0 x) := by
    rw [← Measure.restrict_union hdisj measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have h1 :
      (volume.restrict (Ico (-y) 0)).map (fun u ↦ circleRotation x y u - u) =
        ENNReal.ofReal y • Measure.dirac x := by
    have hcongr :
        (volume.restrict (Ico (-y) 0)).map (fun u ↦ circleRotation x y u - u) =
          (volume.restrict (Ico (-y) 0)).map (fun _ ↦ x) := by
      refine Measure.map_congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun u hu ↦ by
        rw [circleRotation_of_lt_zero hu.2]
        ring
    rw [hcongr, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_neg_eq_add,
      zero_add]
  have h2 :
      (volume.restrict (Ico 0 x)).map (fun u ↦ circleRotation x y u - u) =
        ENNReal.ofReal x • Measure.dirac (-y) := by
    have hcongr :
        (volume.restrict (Ico 0 x)).map (fun u ↦ circleRotation x y u - u) =
          (volume.restrict (Ico 0 x)).map (fun _ ↦ -y) := by
      refine Measure.map_congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun u hu ↦ by
        rw [circleRotation_of_nonneg hu.1]
        ring
    rw [hcongr, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [hsplit, Measure.map_add _ _ hmeas, h1, h2]

/-- Fiber measure $\int_{-y}^{x} \delta_{(R_{x, y} u, u)} \, du$ on $\mathbb{R} \times \mathbb{R}$,
defined for $x, y > 0$ as the pushforward of restricted Lebesgue measure on $[-y, x)$ under
$u \mapsto (R_{x, y} u, u)$, and $0$ off $(0, \infty)^2$. -/
noncomputable def rotationFiberMeasure (p : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  if 0 < p.1 ∧ 0 < p.2 then
    (volume.restrict (Ico (-p.2) p.1)).map (fun u ↦ (circleRotation p.1 p.2 u, u))
  else
    0

theorem rotationFiberMeasure_def (p : ℝ × ℝ) :
    rotationFiberMeasure p =
      if 0 < p.1 ∧ 0 < p.2 then
        (volume.restrict (Ico (-p.2) p.1)).map (fun u ↦ (circleRotation p.1 p.2 u, u))
      else
        0 :=
  (rfl)

@[simp]
theorem rotationFiberMeasure_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rotationFiberMeasure (x, y) =
      (volume.restrict (Ico (-y) x)).map (fun u ↦ (circleRotation x y u, u)) := by
  simp [rotationFiberMeasure_def, hx, hy]

/-- Measurability of `rotationFiberMeasure` with respect to the Giry $\sigma$-algebra on
`Measure (ℝ × ℝ)`. -/
theorem measurable_rotationFiberMeasure : Measurable rotationFiberMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hquad : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hfun_eq :
      (fun p : ℝ × ℝ ↦ rotationFiberMeasure p s) =
        Set.indicator {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
          (fun p : ℝ × ℝ ↦
            ∫⁻ u,
              Set.indicator {q : (ℝ × ℝ) × ℝ | -q.1.2 ≤ q.2 ∧ q.2 < q.1.1}
                (fun q ↦ Set.indicator s 1 (circleRotation q.1.1 q.1.2 q.2, q.2)) (p, u)
                ∂volume) := by
    ext ⟨x, y⟩
    by_cases hxy : 0 < x ∧ 0 < y
    · rw [indicator_of_mem hxy, rotationFiberMeasure_of_pos hxy.1 hxy.2]
      have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
        (measurable_circleRotation_apply x y).prodMk measurable_id
      rw [Measure.map_apply hpair hs, ← lintegral_indicator_one (hpair hs),
        ← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ico (-y) x
      · simp only [Set.mem_Ico] at hu
        simp [hu]
        rfl
      · simp only [Set.mem_Ico] at hu
        have hnot : ¬ (-y ≤ u ∧ u < x) := fun h ↦ hu h
        simp [hnot]
    · simp [rotationFiberMeasure_def, hxy]
  rw [hfun_eq]
  refine Measurable.indicator ?_ hquad
  refine Measurable.lintegral_prod_right' ?_
  have hIco_set : MeasurableSet {q : (ℝ × ℝ) × ℝ | -q.1.2 ≤ q.2 ∧ q.2 < q.1.1} :=
    (measurableSet_le (measurable_snd.comp measurable_fst).neg measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  refine Measurable.indicator ?_ hIco_set
  exact (measurable_one.indicator hs).comp (measurable_circleRotation.prodMk measurable_snd)

/-- Total mass of `rotationFiberMeasure (x, y)` for $x, y > 0$ equals $x + y$. -/
theorem rotationFiberMeasure_univ_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rotationFiberMeasure (x, y) univ = ENNReal.ofReal (x + y) := by
  have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
    (measurable_circleRotation_apply x y).prodMk measurable_id
  rw [rotationFiberMeasure_of_pos hx hy, Measure.map_apply hpair MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_neg_eq_add]

/-- First and second marginals of `rotationFiberMeasure (x, y)` both equal restricted Lebesgue
measure on $[-y, x)$. -/
theorem map_fst_rotationFiberMeasure_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (rotationFiberMeasure (x, y)).map Prod.fst = volume.restrict (Ico (-y) x) := by
  have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
    (measurable_circleRotation_apply x y).prodMk measurable_id
  rw [rotationFiberMeasure_of_pos hx hy, Measure.map_map measurable_fst hpair]
  exact map_circleRotation_volume_Ico hx hy

theorem map_snd_rotationFiberMeasure_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (rotationFiberMeasure (x, y)).map Prod.snd = volume.restrict (Ico (-y) x) := by
  have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
    (measurable_circleRotation_apply x y).prodMk measurable_id
  rw [rotationFiberMeasure_of_pos hx hy, Measure.map_map measurable_snd hpair]
  exact Measure.map_id

theorem map_fst_rotationFiberMeasure_eq_map_snd (p : ℝ × ℝ) :
    (rotationFiberMeasure p).map Prod.fst = (rotationFiberMeasure p).map Prod.snd := by
  rcases p with ⟨x, y⟩
  by_cases hxy : 0 < x ∧ 0 < y
  · rw [map_fst_rotationFiberMeasure_of_pos hxy.1 hxy.2,
      map_snd_rotationFiberMeasure_of_pos hxy.1 hxy.2]
  · simp [rotationFiberMeasure_def, hxy]

/-- Difference pushforward of `rotationFiberMeasure (x, y)` equals $y \delta_x + x \delta_{-y}$
for $x, y > 0$. -/
theorem map_sub_rotationFiberMeasure_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (rotationFiberMeasure (x, y)).map (fun q ↦ q.1 - q.2) =
      ENNReal.ofReal y • Measure.dirac x + ENNReal.ofReal x • Measure.dirac (-y) := by
  have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
    (measurable_circleRotation_apply x y).prodMk measurable_id
  have hsub : Measurable fun q : ℝ × ℝ ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  rw [rotationFiberMeasure_of_pos hx hy, Measure.map_map hsub hpair]
  exact map_circleRotation_sub_self_volume_Ico hx hy

/-- Whitmeyer's coupling measure $\nu$ on $\mathbb{R} \times \mathbb{R}$ associated to $\mu$:
$\delta_{(0, 0)}$ when $a = 0$, and otherwise
$p_0 \delta_{(0, 0)} + \frac{1}{a} \int_{(0, \infty)^2} \int_{-y}^{x}
\delta_{(R_{x, y} u, u)} \, du \, \mu_+(dx) \, \mu_-(dy)$. -/
noncomputable def couplingMeasure (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  if posFirstMoment μ = 0 then
    Measure.dirac (0, 0)
  else
    μ ({0} : Set ℝ) • Measure.dirac (0, 0) +
      (ENNReal.ofReal (posFirstMoment μ))⁻¹ •
        ((posPartMeasure μ).prod (negPartMeasure μ)).bind rotationFiberMeasure

theorem couplingMeasure_def (μ : Measure ℝ) :
    couplingMeasure μ =
      if posFirstMoment μ = 0 then
        Measure.dirac (0, 0)
      else
        μ ({0} : Set ℝ) • Measure.dirac (0, 0) +
          (ENNReal.ofReal (posFirstMoment μ))⁻¹ •
            ((posPartMeasure μ).prod (negPartMeasure μ)).bind rotationFiberMeasure :=
  (rfl)

@[simp]
theorem couplingMeasure_of_posFirstMoment_eq_zero {μ : Measure ℝ} (ha : posFirstMoment μ = 0) :
    couplingMeasure μ = Measure.dirac (0, 0) := by
  simp [couplingMeasure_def, ha]

theorem couplingMeasure_of_posFirstMoment_ne_zero {μ : Measure ℝ} (ha : posFirstMoment μ ≠ 0) :
    couplingMeasure μ =
      μ ({0} : Set ℝ) • Measure.dirac (0, 0) +
        (ENNReal.ofReal (posFirstMoment μ))⁻¹ •
          ((posPartMeasure μ).prod (negPartMeasure μ)).bind rotationFiberMeasure := by
  simp [couplingMeasure_def, ha]

private theorem ae_pos_prod_pos_neg (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ p ∂(posPartMeasure μ).prod (negPartMeasure μ), 0 < p.1 ∧ 0 < p.2 := by
  have hp : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  rw [Measure.ae_prod_iff_ae_ae hp]
  exact (ae_pos_posPartMeasure μ).mono fun _ hx ↦
    (ae_pos_negPartMeasure μ).mono fun _ hy ↦ ⟨hx, hy⟩

private theorem lintegral_ofReal_posPartMeasure {μ : Measure ℝ} (h_int : Integrable id μ) :
    ∫⁻ x, ENNReal.ofReal x ∂posPartMeasure μ = ENNReal.ofReal (posFirstMoment μ) := by
  rw [posFirstMoment_def]
  have hnonneg : 0 ≤ᵐ[posPartMeasure μ] (id : ℝ → ℝ) := (ae_pos_posPartMeasure μ).mono
    fun _ hx ↦ hx.le
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_id_posPartMeasure h_int) hnonneg).symm

private theorem lintegral_ofReal_negPartMeasure {μ : Measure ℝ} (h_int : Integrable id μ)
    (h_zero : ∫ z, z ∂μ = 0) :
    ∫⁻ y, ENNReal.ofReal y ∂negPartMeasure μ = ENNReal.ofReal (posFirstMoment μ) := by
  rw [posFirstMoment_eq_integral_negPartMeasure h_int h_zero]
  have hnonneg : 0 ≤ᵐ[negPartMeasure μ] (id : ℝ → ℝ) := (ae_pos_negPartMeasure μ).mono
    fun _ hy ↦ hy.le
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_id_negPartMeasure h_int) hnonneg).symm

/-- Total mass of the bound fiber measure equals $a (\mu_-(\mathbb{R}) + \mu_+(\mathbb{R}))$. -/
private theorem bind_rotationFiberMeasure_univ {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) :
    (((posPartMeasure μ).prod (negPartMeasure μ)).bind rotationFiberMeasure) univ =
      ENNReal.ofReal (posFirstMoment μ) *
        (posPartMeasure μ univ + negPartMeasure μ univ) := by
  rw [Measure.bind_apply MeasurableSet.univ measurable_rotationFiberMeasure.aemeasurable]
  have hcongr :
      (fun p : ℝ × ℝ ↦ rotationFiberMeasure p univ) =ᵐ[(posPartMeasure μ).prod (negPartMeasure μ)]
        fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 + ENNReal.ofReal p.2 := by
    refine (ae_pos_prod_pos_neg μ).mono fun p hp ↦ ?_
    rcases p with ⟨x, y⟩
    rcases hp with ⟨hx, hy⟩
    dsimp only
    rw [rotationFiberMeasure_univ_of_pos hx hy, ENNReal.ofReal_add hx.le hy.le]
  rw [lintegral_congr_ae hcongr,
    lintegral_add_left (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp measurable_fst)]
  have h1 :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 ∂(posPartMeasure μ).prod (negPartMeasure μ) =
        ENNReal.ofReal (posFirstMoment μ) * negPartMeasure μ univ := by
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_ofReal_posPartMeasure h_int]
  have h2 :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2 ∂(posPartMeasure μ).prod (negPartMeasure μ) =
        ENNReal.ofReal (posFirstMoment μ) * posPartMeasure μ univ := by
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (ENNReal.measurable_ofReal.comp measurable_snd).aemeasurable]
    simp only [lintegral_ofReal_negPartMeasure h_int h_zero, lintegral_const]
  rw [h1, h2, mul_add, add_comm (ENNReal.ofReal (posFirstMoment μ) * posPartMeasure μ univ)]

/-- For any integrable mean-zero probability measure $\mu$, the coupling $\nu$ is a probability
measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_couplingMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) :
    IsProbabilityMeasure (couplingMeasure μ) := by
  by_cases ha : posFirstMoment μ = 0
  · rw [couplingMeasure_of_posFirstMoment_eq_zero ha]
    infer_instance
  · constructor
    rw [couplingMeasure_of_posFirstMoment_ne_zero ha]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      bind_rotationFiberMeasure_univ h_int h_zero]
    have ha_pos : 0 < posFirstMoment μ :=
      lt_of_le_of_ne (posFirstMoment_nonneg μ) (Ne.symm ha)
    have ha_ne_zero : ENNReal.ofReal (posFirstMoment μ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr ha_pos).ne'
    have ha_ne_top : ENNReal.ofReal (posFirstMoment μ) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha_ne_zero ha_ne_top, one_mul]
    have hdecomp := congr_arg (fun m : Measure ℝ ↦ m univ)
      (measure_eq_dirac_zero_add_posPart_add_map_neg_negPart μ)
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ] at hdecomp
    rw [add_assoc] at hdecomp
    exact hdecomp

/-- The first and second marginals of `couplingMeasure μ` coincide ($X \stackrel{d}{=} Y$). -/
theorem map_fst_couplingMeasure_eq_map_snd (μ : Measure ℝ) :
    (couplingMeasure μ).map Prod.fst = (couplingMeasure μ).map Prod.snd := by
  by_cases ha : posFirstMoment μ = 0
  · simp [couplingMeasure_of_posFirstMoment_eq_zero ha]
  · rw [couplingMeasure_of_posFirstMoment_ne_zero ha,
      Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd]
    congr 2
    rw [Measure.map_bind measurable_rotationFiberMeasure.aemeasurable measurable_fst.aemeasurable,
      Measure.map_bind measurable_rotationFiberMeasure.aemeasurable measurable_snd.aemeasurable]
    congr 1
    ext p : 1
    exact map_fst_rotationFiberMeasure_eq_map_snd p

/-- Marginals stated via `Measure.fst` and `Measure.snd`. -/
theorem fst_couplingMeasure_eq_snd (μ : Measure ℝ) :
    (couplingMeasure μ).fst = (couplingMeasure μ).snd :=
  map_fst_couplingMeasure_eq_map_snd μ

/-- Pushforward of the bound fiber measure under subtraction equals
$a (\mu_+ + (-\mathrm{id})_\# \mu_-)$. -/
private theorem map_sub_bind_rotationFiberMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) :
    (((posPartMeasure μ).prod (negPartMeasure μ)).bind rotationFiberMeasure).map
        (fun q ↦ q.1 - q.2) =
      ENNReal.ofReal (posFirstMoment μ) •
        (posPartMeasure μ + (negPartMeasure μ).map Neg.neg) := by
  have hsub : Measurable fun q : ℝ × ℝ ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  rw [Measure.map_bind measurable_rotationFiberMeasure.aemeasurable hsub.aemeasurable]
  ext s hs
  rw [Measure.bind_apply hs (Measurable.aemeasurable (by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    have hmap :
        (fun p : ℝ × ℝ ↦ (rotationFiberMeasure p).map (fun q ↦ q.1 - q.2) t) =
          fun p ↦ rotationFiberMeasure p ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' t) := by
      ext p
      exact Measure.map_apply hsub ht
    rw [hmap]
    exact (Measure.measurable_coe (hsub ht)).comp measurable_rotationFiberMeasure))]
  have hcongr :
      (fun p : ℝ × ℝ ↦ (rotationFiberMeasure p).map (fun q ↦ q.1 - q.2) s) =ᵐ[
          (posPartMeasure μ).prod (negPartMeasure μ)]
        fun p : ℝ × ℝ ↦
          ENNReal.ofReal p.2 * Set.indicator s 1 p.1 +
            ENNReal.ofReal p.1 * Set.indicator s 1 (-p.2) := by
    refine (ae_pos_prod_pos_neg μ).mono fun p hp ↦ ?_
    rcases p with ⟨x, y⟩
    rcases hp with ⟨hx, hy⟩
    dsimp only
    rw [map_sub_rotationFiberMeasure_of_pos hx hy, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
  rw [lintegral_congr_ae hcongr]
  have hm1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * Set.indicator s 1 p.1 :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul
      ((measurable_one.indicator hs).comp measurable_fst)
  have hm2 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * Set.indicator s 1 (-p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_one.indicator hs).comp measurable_snd.neg)
  rw [lintegral_add_left (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * Set.indicator s 1 p.1) hm1]
  have hterm1 :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2 * Set.indicator s 1 p.1
          ∂(posPartMeasure μ).prod (negPartMeasure μ) =
        ENNReal.ofReal (posFirstMoment μ) * posPartMeasure μ s := by
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * Set.indicator s 1 p.1)
      hm1.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y, ENNReal.ofReal y * Set.indicator s 1 x ∂negPartMeasure μ =
          ENNReal.ofReal (posFirstMoment μ) * Set.indicator s 1 x := fun x ↦ by
      rw [lintegral_mul_const _ ENNReal.measurable_ofReal,
        lintegral_ofReal_negPartMeasure h_int h_zero]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (measurable_one.indicator hs), lintegral_indicator_one hs]
  have hterm2 :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * Set.indicator s 1 (-p.2)
          ∂(posPartMeasure μ).prod (negPartMeasure μ) =
        ENNReal.ofReal (posFirstMoment μ) * (negPartMeasure μ).map Neg.neg s := by
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * Set.indicator s 1 (-p.2))
      hm2.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y, ENNReal.ofReal x * Set.indicator s 1 (-y) ∂negPartMeasure μ =
          ENNReal.ofReal x * (negPartMeasure μ).map Neg.neg s := fun x ↦ by
      change ∫⁻ y, ENNReal.ofReal x * (s.indicator 1 ∘ Neg.neg) y ∂negPartMeasure μ = _
      rw [lintegral_const_mul _ ((measurable_one.indicator hs).comp measurable_neg)]
      congr 1
      rw [Measure.map_apply measurable_neg hs, ← lintegral_indicator_one (measurable_neg hs)]
      rfl
    simp_rw [hinner]
    rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_ofReal_posPartMeasure h_int]
  rw [hterm1, hterm2, ← mul_add, smul_apply, add_apply, smul_eq_mul]

/-- Pushforward of `couplingMeasure μ` under subtraction $(u, v) \mapsto u - v$ recovers $\mu$
whenever $\mu$ is an integrable mean-zero probability measure on $\mathbb{R}$. -/
theorem map_sub_couplingMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) :
    (couplingMeasure μ).map (fun q ↦ q.1 - q.2) = μ := by
  have hsub : Measurable fun q : ℝ × ℝ ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  by_cases ha : posFirstMoment μ = 0
  · rw [couplingMeasure_of_posFirstMoment_eq_zero ha, Measure.map_dirac' hsub, sub_self,
      eq_dirac_zero_of_posFirstMoment_eq_zero h_int h_zero ha]
  · rw [couplingMeasure_of_posFirstMoment_ne_zero ha, Measure.map_add _ _ hsub,
      Measure.map_smul _ hsub.aemeasurable, Measure.map_smul _ hsub.aemeasurable,
      Measure.map_dirac' hsub, sub_self, map_sub_bind_rotationFiberMeasure h_int h_zero, smul_smul]
    have ha_pos : 0 < posFirstMoment μ :=
      lt_of_le_of_ne (posFirstMoment_nonneg μ) (Ne.symm ha)
    have ha_ne_zero : ENNReal.ofReal (posFirstMoment μ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr ha_pos).ne'
    have ha_ne_top : ENNReal.ofReal (posFirstMoment μ) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.inv_mul_cancel ha_ne_zero ha_ne_top, one_smul, ← add_assoc,
      measure_eq_dirac_zero_add_posPart_add_map_neg_negPart]

end Papers.arxiv_2607_05460
