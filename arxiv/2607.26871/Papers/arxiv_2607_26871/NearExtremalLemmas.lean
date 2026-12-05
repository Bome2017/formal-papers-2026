module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.OneCoordApprox
public import Papers.arxiv_2607_26871.Sections

/-!
# Near-Extremal Variance Bounds, Antistar Exclusion, and Two-Coordinate Star Slices

Structural lemmas for near-extremal biased cross-intersecting families in `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms: measure and variance pinching away
from $0$ and $1$, exclusion of complementary antistars for increasing families, two-coordinate
conditioning slices for star-center alignment, and explicit dimension-free stability constants.

## Main declarations

- `Papers.arxiv_2607_26871.nearExtremal_measure_and_variance_bounds`: pinching of
  $\mu_1(\mathcal{A}), \mu_2(\mathcal{B}) \in [\rho_0, 1 - \rho_0]$ and lower bounds
  $\mathrm{Var}_{\mu_1}(\mathbf{1}_{\mathcal{A}}), \mathrm{Var}_{\mu_2}(\mathbf{1}_{\mathcal{B}})
  \ge \rho_0 (1 - \rho_0)$ where $\rho_0 = p q / 2$.
- `Papers.arxiv_2607_26871.biasedMeasure_symmDiff_univ_le_two_mul_of_antiStar`: any increasing
  family within $\mu_{\mathbf{r}}$-distance $d$ of $\overline{\mathcal{S}}_j$ ($r_i \in (0, 1/2)$)
  lies within distance $2 d$ of $2^\iota$.
- `Papers.arxiv_2607_26871.starAlignLip`, `Papers.arxiv_2607_26871.starAlignDelta0`,
  `Papers.arxiv_2607_26871.puncturedPair`, `Papers.arxiv_2607_26871.pairSlice`,
  `Papers.arxiv_2607_26871.crossIntersecting_pairSlice`,
  `Papers.arxiv_2607_26871.mul_one_sub_pairSlice_le_diff_starFamily`,
  `Papers.arxiv_2607_26871.sqrt_lt_pairSlice_biasedMeasure`,
  `Papers.arxiv_2607_26871.nonempty_puncturedPair_of_pos_pairSlice`: two-coordinate conditioning
  slice reduction for aligning approximate star centers.
- `Papers.arxiv_2607_26871.stabilityCStar`, `Papers.arxiv_2607_26871.stabilityEps0`,
  `Papers.arxiv_2607_26871.stabilityConst`: explicit dimension-free constants $C_*(p, q)$,
  $\varepsilon_0(p, q)$, and $c(p, q)$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 3.2:  (lines 5209–5314),
     (lines 5324–5435), and two-coordinate slice estimates in
     (lines 5542–5716).
  - Section 3.3: explicit stability constants $C_*$, $\varepsilon_0$, and $c(p, q)$
    (lines 5810–5836, 6061–6066).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open scoped symmDiff

/-! ### Measure pinching and variance lower bound -/

/-- Upper bound $\mu_{\mathbf{p}}(\mathcal{A}) + \mu_{\mathbf{q}}(\mathcal{B}) \le 1$ when
$\mathcal{A}$ is increasing, $\mathcal{A}, \mathcal{B}$ are cross-intersecting, and
$p_\ell + q_\ell \le 1$ for every coordinate $\ell$. -/
private theorem add_biasedMeasure_le_one_of_isUpperSet_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p_vec q_vec : ι → ℝ} (hp0 : ∀ ℓ, 0 ≤ p_vec ℓ) (hq_Icc : ∀ ℓ, q_vec ℓ ∈ Set.Icc 0 1)
    (hpq1 : ∀ ℓ, p_vec ℓ + q_vec ℓ ≤ 1)
    {𝒜 ℬ : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p_vec 𝒜 + biasedMeasure q_vec ℬ ≤ 1 := by
  have hsub : ℬ ⊆ transversal 𝒜 := crossIntersecting_iff_subset_transversal.mp hcross
  have hB_le : biasedMeasure q_vec ℬ ≤ 1 - biasedMeasure (complVec q_vec) 𝒜 :=
    (biasedMeasure_mono hq_Icc hsub).trans_eq (biasedMeasure_transversal h𝒜 q_vec)
  have hmono : biasedMeasure p_vec 𝒜 ≤ biasedMeasure (complVec q_vec) 𝒜 :=
    biasedMeasure_mono_coord hp0 (fun ℓ ↦ by rw [complVec_apply]; linarith [(hq_Icc ℓ).1])
      (fun ℓ ↦ by rw [complVec_apply]; linarith [hpq1 ℓ]) h𝒜
  linarith

/-- Near-extremal increasing cross-intersecting families have measures pinched in
$[\rho_0, 1 - \rho_0]$ and indicator variances at least $\rho_0 (1 - \rho_0)$, where
$\rho_0 = p q / 2$. -/
theorem nearExtremal_measure_and_variance_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2)
    {p_vec q_vec : ι → ℝ}
    (hp_vec : ∀ ℓ, 0 < p_vec ℓ ∧ p_vec ℓ ≤ p)
    (hq_vec : ∀ ℓ, 0 < q_vec ℓ ∧ q_vec ℓ ≤ q)
    {𝒜 ℬ : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (hℬ : IsUpperSet ℬ)
    (hcross : Set.CrossIntersecting 𝒜 ℬ) (hε_half : ε ≤ 1 / 2)
    (hmeas : (1 - ε) * (p * q) ≤ biasedMeasure p_vec 𝒜 * biasedMeasure q_vec ℬ) :
    let ρ₀ := p * q / 2
    ρ₀ ≤ biasedMeasure p_vec 𝒜 ∧ biasedMeasure p_vec 𝒜 ≤ 1 - ρ₀ ∧
      ρ₀ ≤ biasedMeasure q_vec ℬ ∧ biasedMeasure q_vec ℬ ≤ 1 - ρ₀ ∧
      ρ₀ * (1 - ρ₀) ≤ biasedVariance p_vec (𝒜.indicator 1) ∧
      ρ₀ * (1 - ρ₀) ≤ biasedVariance q_vec (ℬ.indicator 1) := by
  intro ρ₀
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq_pos : 0 < p * q := mul_pos hp0 hq
  have hp_Icc : ∀ ℓ, p_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hp_vec ℓ).1.le, by linarith [(hp_vec ℓ).2]⟩
  have hq_Icc : ∀ ℓ, q_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hq_vec ℓ).1.le, by linarith [(hq_vec ℓ).2, hqp]⟩
  set a := biasedMeasure p_vec 𝒜
  set b := biasedMeasure q_vec ℬ
  have ha0 : 0 ≤ a := biasedMeasure_nonneg hp_Icc 𝒜
  have ha1 : a ≤ 1 := biasedMeasure_le_one hp_Icc 𝒜
  have hb0 : 0 ≤ b := biasedMeasure_nonneg hq_Icc ℬ
  have hb1 : b ≤ 1 := biasedMeasure_le_one hq_Icc ℬ
  have hρ_le_prod : ρ₀ ≤ a * b := by
    have h1 : ρ₀ ≤ (1 - ε) * (p * q) := by
      dsimp only [ρ₀]
      nlinarith
    exact h1.trans hmeas
  have ha_ge : ρ₀ ≤ a := by nlinarith
  have hb_ge : ρ₀ ≤ b := by nlinarith
  have hab_sum1 : a + b ≤ 1 :=
    add_biasedMeasure_le_one_of_isUpperSet_left (fun ℓ ↦ (hp_vec ℓ).1.le) hq_Icc
      (fun ℓ ↦ by linarith [(hp_vec ℓ).2, (hq_vec ℓ).2, hqp, hp]) h𝒜 hcross
  have hba_sum1 : b + a ≤ 1 :=
    add_biasedMeasure_le_one_of_isUpperSet_left (fun ℓ ↦ (hq_vec ℓ).1.le) hp_Icc
      (fun ℓ ↦ by linarith [(hp_vec ℓ).2, (hq_vec ℓ).2, hqp, hp]) hℬ hcross.symm
  have ha_le : a ≤ 1 - ρ₀ := by linarith [hab_sum1, hb_ge]
  have hb_le : b ≤ 1 - ρ₀ := by linarith [hba_sum1, ha_ge]
  have hvarA : ρ₀ * (1 - ρ₀) ≤ biasedVariance p_vec (𝒜.indicator 1) := by
    rw [biasedVariance_indicator_one]
    change ρ₀ * (1 - ρ₀) ≤ a * (1 - a)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha_ge) (sub_nonneg.mpr ha_le)]
  have hvarB : ρ₀ * (1 - ρ₀) ≤ biasedVariance q_vec (ℬ.indicator 1) := by
    rw [biasedVariance_indicator_one]
    change ρ₀ * (1 - ρ₀) ≤ b * (1 - b)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb_ge) (sub_nonneg.mpr hb_le)]
  exact ⟨ha_ge, ha_le, hb_ge, hb_le, hvarA, hvarB⟩

/-! ### Exclusion of complementary antistars -/

/-- If an increasing family $\mathcal{A}$ satisfies
$\mu_{\mathbf{r}}(\mathcal{A} \triangle \overline{\mathcal{S}}_j) \le d$ for weights
$r_i \in (0, 1/2)$, then $\mu_{\mathbf{r}}(\mathcal{A} \triangle 2^\iota) \le 2 d$. -/
theorem biasedMeasure_symmDiff_univ_le_two_mul_of_antiStar {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Ioo 0 (1 / 2))
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) (j : ι) {d : ℝ}
    (hd : biasedMeasure r (𝒜 ∆ antiStarFamily j) ≤ d) :
    biasedMeasure r (𝒜 ∆ Set.univ) ≤ 2 * d := by
  classical
  set rj := r j
  have hrj0 : 0 < rj := (hr j).1
  have hrj_half : rj < 1 / 2 := (hr j).2
  let r_del := deleteCoord r j
  have hr_del_Icc : ∀ k : {k : ι // k ≠ j}, r_del k ∈ Set.Icc 0 1 := fun k ↦ by
    simp only [r_del, deleteCoord_apply]
    exact ⟨(hr k.1).1.le, by linarith [(hr k.1).2]⟩
  set x := biasedMeasure r_del (sectionAbsent 𝒜 j)
  set y := biasedMeasure r_del (sectionPresent 𝒜 j)
  have hx0 : 0 ≤ x := biasedMeasure_nonneg hr_del_Icc _
  have hxy : x ≤ y :=
    biasedMeasure_mono hr_del_Icc (sectionAbsent_subset_sectionPresent h𝒜 j)
  have hy1 : y ≤ 1 := biasedMeasure_le_one hr_del_Icc _
  -- Decompose μ_r(𝒜 ∆ antiStarFamily j) = (1 - r_j)(1 - x) + r_j y
  have habs_symm : sectionAbsent (𝒜 ∆ antiStarFamily j) j = (sectionAbsent 𝒜 j)ᶜ := by
    ext S
    have hnot : j ∉ embedWithout j S := notMem_embedWithout_self j S
    by_cases hS : embedWithout j S ∈ 𝒜 <;> simp [symmDiff, hS, hnot]
  have hpres_symm : sectionPresent (𝒜 ∆ antiStarFamily j) j = sectionPresent 𝒜 j := by
    ext S
    have hmem : j ∈ insert j (embedWithout j S) := Finset.mem_insert_self j _
    by_cases hS : insert j (embedWithout j S) ∈ 𝒜 <;> simp [symmDiff, hS, hmem]
  have hanti_eq : biasedMeasure r (𝒜 ∆ antiStarFamily j) = (1 - rj) * (1 - x) + rj * y := by
    rw [biasedMeasure_eq_add_sections r (𝒜 ∆ antiStarFamily j) j, habs_symm, hpres_symm,
      biasedMeasure_compl]
  -- Deduce r_j ≤ d from x ≤ y ≤ 1 and r_j < 1 / 2
  have hrj_le_d : rj ≤ d := by
    have h1 : (1 - rj) * (1 - y) + rj * y ≤ (1 - rj) * (1 - x) + rj * y := by nlinarith
    have h2 : rj ≤ (1 - rj) * (1 - y) + rj * y := by nlinarith
    linarith [hanti_eq, hd]
  -- Compute μ_r(𝒜 ∆ univ) = 1 - μ_r(𝒜) = (1 - r_j)(1 - x) + r_j(1 - y) ≤ d + r_j ≤ 2d
  have huniv_symm : 𝒜 ∆ (Set.univ : Set (Finset ι)) = 𝒜ᶜ := by
    ext A
    by_cases hA : A ∈ 𝒜 <;> simp [symmDiff, hA]
  rw [huniv_symm, biasedMeasure_compl, biasedMeasure_eq_add_sections r 𝒜 j]
  change 1 - ((1 - rj) * x + rj * y) ≤ 2 * d
  nlinarith [hanti_eq, hd, hrj_le_d]

/-! ### Two-coordinate conditioning slice for star alignment -/

/-- Sensitivity constant $L(p, q) = \frac{3}{p q (1 - p)}$ in the star-alignment argument. -/
def starAlignLip (p q : ℝ) : ℝ :=
  3 / (p * q * (1 - p))

/-- Unfolding equation for `starAlignLip`. -/
theorem starAlignLip_def (p q : ℝ) : starAlignLip p q = 3 / (p * q * (1 - p)) := by
  rfl

/-- Positivity of `starAlignLip p q` for $0 < q \le p < 1/2$. -/
theorem starAlignLip_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < starAlignLip p q := by
  rw [starAlignLip_def]
  have hp0 : 0 < p := hq.trans_le hqp
  have h1p : 0 < 1 - p := by linarith
  positivity

/-- Threshold $\delta_0(p, q) = \min\!\left\{\frac{2 p q}{3 (1 + p q)},
\frac{1 - \sqrt{p q}}{2 L(p, q)}\right\}$ for aligning approximate star centers. -/
def starAlignDelta0 (p q : ℝ) : ℝ :=
  min (2 * (p * q) / (3 * (1 + p * q))) ((1 - Real.sqrt (p * q)) / (2 * starAlignLip p q))

/-- Unfolding equation for `starAlignDelta0`. -/
theorem starAlignDelta0_def (p q : ℝ) :
    starAlignDelta0 p q =
      min (2 * (p * q) / (3 * (1 + p * q))) ((1 - Real.sqrt (p * q)) / (2 * starAlignLip p q)) := by
  rfl

/-- Positivity of `starAlignDelta0 p q` for $0 < q \le p < 1/2$. -/
theorem starAlignDelta0_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < starAlignDelta0 p q := by
  rw [starAlignDelta0_def]
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq_pos : 0 < p * q := mul_pos hp0 hq
  have hpq_lt1 : p * q < 1 := by nlinarith
  have hsqrt_lt1 : Real.sqrt (p * q) < 1 := by
    calc Real.sqrt (p * q) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpq_pos.le hpq_lt1
      _ = 1 := Real.sqrt_one
  have hL : 0 < starAlignLip p q := starAlignLip_pos hq hqp hp
  have h1 : 0 < 2 * (p * q) / (3 * (1 + p * q)) := by positivity
  have h2 : 0 < (1 - Real.sqrt (p * q)) / (2 * starAlignLip p q) :=
    div_pos (sub_pos.mpr hsqrt_lt1) (by positivity)
  exact lt_min h1 h2

/-- The punctured index set $N = \iota \setminus \{a, b\}$. -/
def puncturedPair {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) : Finset ι :=
  Finset.univ.filter fun i ↦ i ≠ a ∧ i ≠ b

/-- Unfolding equation for `puncturedPair`. -/
theorem puncturedPair_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    puncturedPair a b = Finset.univ.filter fun i ↦ i ≠ a ∧ i ≠ b := by
  rfl

/-- Membership characterization for `puncturedPair`. -/
@[simp, grind =] theorem mem_puncturedPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b i : ι} : i ∈ puncturedPair a b ↔ i ≠ a ∧ i ≠ b := by
  simp [puncturedPair]

/-- Symmetry `puncturedPair a b = puncturedPair b a`. -/
theorem puncturedPair_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    puncturedPair a b = puncturedPair b a := by
  ext i
  simp [and_comm]

/-- Two-coordinate conditioning slice
$\{R \subseteq N : R \cup \{a\} \in \mathcal{A}\}$ on a subset $N \subseteq \iota$. -/
def pairSlice {ι : Type*} [DecidableEq ι] (N : Finset ι) (a : ι)
    (𝒜 : Set (Finset ι)) : Set (Finset ↥N) :=
  {R | insert a (R.map (Function.Embedding.subtype _)) ∈ 𝒜}

/-- Unfolding equation for `pairSlice`. -/
theorem pairSlice_def {ι : Type*} [DecidableEq ι] (N : Finset ι) (a : ι)
    (𝒜 : Set (Finset ι)) :
    pairSlice N a 𝒜 = {R | insert a (R.map (Function.Embedding.subtype _)) ∈ 𝒜} := by
  rfl

/-- Membership characterization for `pairSlice`. -/
@[simp, grind =] theorem mem_pairSlice {ι : Type*} [DecidableEq ι] {N : Finset ι} {a : ι}
    {𝒜 : Set (Finset ι)} {R : Finset ↥N} :
    R ∈ pairSlice N a 𝒜 ↔ insert a (R.map (Function.Embedding.subtype _)) ∈ 𝒜 := by
  rfl

/-- If $\mathcal{A}, \mathcal{B}$ are cross-intersecting and $a \neq b$, then their slices
`pairSlice (puncturedPair a b) a 𝒜` and `pairSlice (puncturedPair a b) b ℬ` on
$N = \iota \setminus \{a, b\}$ are cross-intersecting. -/
theorem crossIntersecting_pairSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) {𝒜 ℬ : Set (Finset ι)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    Set.CrossIntersecting
      (pairSlice (puncturedPair a b) a 𝒜) (pairSlice (puncturedPair a b) b ℬ) := by
  intro R hR T hT hdisj
  refine hcross (mem_pairSlice.mp hR) (mem_pairSlice.mp hT) ?_
  rw [Finset.disjoint_left]
  intro x hxA hxB
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype] at hxA hxB
  rcases hxA with rfl | ⟨⟨y, hyN⟩, hyR, rfl⟩
  · rcases hxB with hba | ⟨⟨z, hzN⟩, _, hza⟩
    · exact hab hba
    · exact (mem_puncturedPair.mp hzN).1 hza
  · rcases hxB with hyb | ⟨⟨z, hzN⟩, hzT, hzy⟩
    · exact (mem_puncturedPair.mp hyN).2 hyb
    · have hyz : (⟨y, hyN⟩ : ↥(puncturedPair a b)) = ⟨z, hzN⟩ := Subtype.ext hzy.symm
      exact Finset.disjoint_left.mp hdisj hyR (hyz ▸ hzT)

/-- Conditioning inequality
$r_a (1 - r_b) (1 - \mu_{\mathbf{r}_N}(\mathcal{C})) \le
\mu_{\mathbf{r}}(\mathcal{S}_a \setminus \mathcal{A})$ on $N = \iota \setminus \{a, b\}$. -/
theorem mul_one_sub_pairSlice_le_diff_starFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (𝒜 : Set (Finset ι)) :
    r a * (1 - r b) *
      (1 - biasedMeasure (fun x : ↥(puncturedPair a b) ↦ r x.1)
        (pairSlice (puncturedPair a b) a 𝒜)) ≤
      biasedMeasure r (starFamily a \ 𝒜) := by
  classical
  set N := puncturedPair a b
  let rN : ↥N → ℝ := fun x ↦ r x.1
  set 𝒞 := pairSlice N a 𝒜
  let f : Finset ↥N → Finset ι := fun R ↦ insert a (R.map (Function.Embedding.subtype _))
  have hmem_f : ∀ (R : Finset ↥N) (x : ι) (hxN : x ∈ N),
      x ∈ f R ↔ (⟨x, hxN⟩ : ↥N) ∈ R := by
    intro R x hxN
    have hxa : x ≠ a := (mem_puncturedPair.mp hxN).1
    simp only [f, Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype, hxa,
      false_or]
    constructor
    · rintro ⟨⟨y, hyN⟩, hyR, rfl⟩
      exact hyR
    · intro hxR
      exact ⟨⟨x, hxN⟩, hxR, rfl⟩
  have hf_inj : Function.Injective f := by
    intro R₁ R₂ h
    ext ⟨x, hxN⟩
    rw [← hmem_f R₁ x hxN, ← hmem_f R₂ x hxN, h]
  have hw_f : ∀ R : Finset ↥N,
      biasedWeight r (f R) = r a * (1 - r b) * biasedWeight rN R := by
    intro R
    rw [biasedWeight_eq_prod_ite, biasedWeight_eq_prod_ite]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    have ha_in : a ∈ f R := Finset.mem_insert_self a _
    have hb_out : b ∉ f R := by
      simp only [f, Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype, not_or]
      refine ⟨hab.symm, ?_⟩
      rintro ⟨⟨z, hzN⟩, _, hzb⟩
      exact (mem_puncturedPair.mp hzN).2 hzb
    simp only [ha_in, hb_out, ↓reduceIte, ← mul_assoc]
    congr 1
    have hN_eq : (Finset.univ.erase a).erase b = N := by
      ext i
      simp [N, puncturedPair, and_comm]
    rw [hN_eq, ← Finset.prod_attach N, Finset.attach_eq_univ]
    refine Finset.prod_congr rfl fun ⟨x, hxN⟩ _ ↦ ?_
    exact if_congr (hmem_f R x hxN) rfl rfl
  rw [← biasedMeasure_compl rN 𝒞, biasedMeasure_def, Finset.mul_sum]
  have hterm : (∑ R : Finset ↥N,
        r a * (1 - r b) * (if R ∈ 𝒞ᶜ then biasedWeight rN R else 0)) =
      ∑ R : Finset ↥N, if R ∈ 𝒞ᶜ then biasedWeight r (f R) else 0 := by
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases hR : R ∈ 𝒞ᶜ <;> simp [hR, hw_f R]
  rw [hterm]
  have hle1 : (∑ R : Finset ↥N, if R ∈ 𝒞ᶜ then biasedWeight r (f R) else 0) ≤
      ∑ R : Finset ↥N, if f R ∈ starFamily a \ 𝒜 then biasedWeight r (f R) else 0 := by
    refine Finset.sum_le_sum fun R _ ↦ ?_
    by_cases hR : R ∈ 𝒞ᶜ
    · have hfR : f R ∈ starFamily a \ 𝒜 :=
        ⟨mem_starFamily.mpr (Finset.mem_insert_self a _), hR⟩
      simp [hR, hfR]
    · simp only [hR, ↓reduceIte]
      split_ifs
      · exact biasedWeight_nonneg hr (f R)
      · exact le_rfl
  have himg : (∑ R : Finset ↥N,
        if f R ∈ starFamily a \ 𝒜 then biasedWeight r (f R) else 0) =
      ∑ A ∈ Finset.univ.image f,
        if A ∈ starFamily a \ 𝒜 then biasedWeight r A else 0 :=
    (Finset.sum_image (f := fun A ↦ if A ∈ starFamily a \ 𝒜 then biasedWeight r A else 0)
      (s := Finset.univ) (g := f) fun _ _ _ _ h ↦ hf_inj h).symm
  rw [biasedMeasure_def]
  refine hle1.trans (himg.trans_le ?_)
  refine Finset.sum_le_univ_sum_of_nonneg fun A ↦ ?_
  split_ifs
  · exact biasedWeight_nonneg hr A
  · exact le_rfl

private theorem biasedMeasure_pairSlice_congr {ι : Type*} [DecidableEq ι]
    {N₁ N₂ : Finset ι} (hN : N₁ = N₂) (r : ι → ℝ) (b : ι) (ℬ : Set (Finset ι)) :
    biasedMeasure (fun x : ↥N₁ ↦ r x.1) (pairSlice N₁ b ℬ) =
      biasedMeasure (fun x : ↥N₂ ↦ r x.1) (pairSlice N₂ b ℬ) := by
  subst hN
  rfl

/-- Under distinct approximate star centers $a \neq b$ and near-extremal product measure with
$0 < \delta < \delta_0(p, q)$, both conditioned slices on $N = \iota \setminus \{a, b\}$ have
restricted measure strictly exceeding $\sqrt{p q}$. -/
theorem sqrt_lt_pairSlice_biasedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q δ : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2)
    {p_vec q_vec : ι → ℝ}
    (hp_vec : ∀ ℓ, 0 < p_vec ℓ ∧ p_vec ℓ ≤ p)
    (hq_vec : ∀ ℓ, 0 < q_vec ℓ ∧ q_vec ℓ ≤ q)
    {a b : ι} (hab : a ≠ b)
    (hδ0 : 0 < δ) (hδ : δ < starAlignDelta0 p q)
    {𝒜 ℬ : Set (Finset ι)}
    (h𝒜_star : biasedMeasure p_vec (𝒜 ∆ starFamily a) ≤ δ)
    (hℬ_star : biasedMeasure q_vec (ℬ ∆ starFamily b) ≤ δ)
    (hmeas : (1 - δ) * (p * q) ≤ biasedMeasure p_vec 𝒜 * biasedMeasure q_vec ℬ) :
    Real.sqrt (p * q) <
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ p_vec x.1)
        (pairSlice (puncturedPair a b) a 𝒜) ∧
    Real.sqrt (p * q) <
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ q_vec x.1)
        (pairSlice (puncturedPair a b) b ℬ) := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hpq_lt1 : p * q < 1 := by nlinarith
  have h1p : 0 < 1 - p := by linarith
  have hp_Icc : ∀ ℓ, p_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hp_vec ℓ).1.le, by linarith [(hp_vec ℓ).2]⟩
  have hq_Icc : ∀ ℓ, q_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hq_vec ℓ).1.le, by linarith [(hq_vec ℓ).2, hqp]⟩
  have hδ_1 : δ < 2 * (p * q) / (3 * (1 + p * q)) :=
    hδ.trans_le (min_le_left _ _)
  have hδ_2 : δ < (1 - Real.sqrt (p * q)) / (2 * starAlignLip p q) :=
    hδ.trans_le (min_le_right _ _)
  -- Deduce μ_1(𝒜), μ_2(ℬ) ≥ (1 - δ) pq and p_a, q_b ≥ pq / 3
  have h𝒜_le1 : biasedMeasure p_vec 𝒜 ≤ 1 := biasedMeasure_le_one hp_Icc 𝒜
  have hℬ_le1 : biasedMeasure q_vec ℬ ≤ 1 := biasedMeasure_le_one hq_Icc ℬ
  have h𝒜_nn : 0 ≤ biasedMeasure p_vec 𝒜 := biasedMeasure_nonneg hp_Icc 𝒜
  have hℬ_nn : 0 ≤ biasedMeasure q_vec ℬ := biasedMeasure_nonneg hq_Icc ℬ
  have h𝒜_ge : (1 - δ) * (p * q) ≤ biasedMeasure p_vec 𝒜 := by nlinarith
  have hℬ_ge : (1 - δ) * (p * q) ≤ biasedMeasure q_vec ℬ := by nlinarith
  have hδ_mul : (1 + p * q) * δ < 2 * (p * q) / 3 := by
    have hpos : 0 < 3 * (1 + p * q) := by positivity
    have hlt := (lt_div_iff₀ hpos).mp hδ_1
    linarith
  have hpa_ge : p * q / 3 ≤ p_vec a := by
    have habs := (abs_biasedMeasure_sub_le_symmDiff hp_Icc 𝒜 (starFamily a)).trans h𝒜_star
    rw [biasedMeasure_starFamily] at habs
    have h1 : biasedMeasure p_vec 𝒜 - p_vec a ≤ δ := (abs_sub_le_iff.mp habs).1
    linarith
  have hqb_ge : p * q / 3 ≤ q_vec b := by
    have habs := (abs_biasedMeasure_sub_le_symmDiff hq_Icc ℬ (starFamily b)).trans hℬ_star
    rw [biasedMeasure_starFamily] at habs
    have h1 : biasedMeasure q_vec ℬ - q_vec b ≤ δ := (abs_sub_le_iff.mp habs).1
    linarith
  -- Lower bound both slice measures by 1 - L δ
  set N := puncturedPair a b
  set μC := biasedMeasure (fun x : ↥N ↦ p_vec x.1) (pairSlice N a 𝒜)
  set μD := biasedMeasure (fun x : ↥N ↦ q_vec x.1) (pairSlice N b ℬ)
  have hμC_le1 : μC ≤ 1 :=
    biasedMeasure_le_one (fun x ↦ hp_Icc x.1) (pairSlice N a 𝒜)
  have hμD_le1 : μD ≤ 1 :=
    biasedMeasure_le_one (fun x ↦ hq_Icc x.1) (pairSlice N b ℬ)
  have hL_pos : 0 < starAlignLip p q := starAlignLip_pos hq hqp hp
  have hLip_mul : starAlignLip p q * (p * q * (1 - p) / 3) = 1 := by
    rw [starAlignLip_def]
    have hpq_ne : p * q ≠ 0 := hpq.ne'
    have h1p_ne : 1 - p ≠ 0 := h1p.ne'
    field_simp
  have hμC_ge : 1 - starAlignLip p q * δ ≤ μC := by
    have hdiff_le : biasedMeasure p_vec (starFamily a \ 𝒜) ≤ δ :=
      (biasedMeasure_mono hp_Icc fun _ h ↦ Or.inr h).trans h𝒜_star
    have hcond := (mul_one_sub_pairSlice_le_diff_starFamily hab hp_Icc 𝒜).trans hdiff_le
    have hpb : 1 - p ≤ 1 - p_vec b := by linarith [(hp_vec b).2]
    have hcoef : p * q * (1 - p) / 3 ≤ p_vec a * (1 - p_vec b) := by
      have hmul := mul_le_mul hpa_ge hpb h1p.le (hp_vec a).1.le
      linarith
    have hprod : (p * q * (1 - p) / 3) * (1 - μC) ≤ δ :=
      (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hμC_le1)).trans hcond
    have hm := mul_le_mul_of_nonneg_left hprod hL_pos.le
    nlinarith [hLip_mul]
  have hμD_ge : 1 - starAlignLip p q * δ ≤ μD := by
    have hdiff_le : biasedMeasure q_vec (starFamily b \ ℬ) ≤ δ :=
      (biasedMeasure_mono hq_Icc fun _ h ↦ Or.inr h).trans hℬ_star
    have hcond_ba := (mul_one_sub_pairSlice_le_diff_starFamily hab.symm hq_Icc ℬ).trans hdiff_le
    have hμD_comm :
        biasedMeasure (fun x : ↥(puncturedPair b a) ↦ q_vec x.1)
          (pairSlice (puncturedPair b a) b ℬ) = μD :=
      biasedMeasure_pairSlice_congr (puncturedPair_comm b a) q_vec b ℬ
    rw [hμD_comm] at hcond_ba
    have hqa : 1 - p ≤ 1 - q_vec a := by linarith [(hq_vec a).2, hqp]
    have hcoef : p * q * (1 - p) / 3 ≤ q_vec b * (1 - q_vec a) := by
      have hmul := mul_le_mul hqb_ge hqa h1p.le (hq_vec b).1.le
      linarith
    have hprod : (p * q * (1 - p) / 3) * (1 - μD) ≤ δ :=
      (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hμD_le1)).trans hcond_ba
    have hm := mul_le_mul_of_nonneg_left hprod hL_pos.le
    nlinarith [hLip_mul]
  -- Conclude √(pq) < 1 - L δ ≤ μC, μD
  have hLδ_lt : 2 * starAlignLip p q * δ < 1 - Real.sqrt (p * q) := by
    have h2L : 0 < 2 * starAlignLip p q := by positivity
    have h := (lt_div_iff₀ h2L).mp hδ_2
    linarith
  have hLδ_pos : 0 < starAlignLip p q * δ := mul_pos hL_pos hδ0
  have hsqrt_lt_one_sub : Real.sqrt (p * q) < 1 - starAlignLip p q * δ := by
    linarith only [hLδ_lt, hLδ_pos]
  exact ⟨hsqrt_lt_one_sub.trans_le hμC_ge, hsqrt_lt_one_sub.trans_le hμD_ge⟩

/-- If both conditioned slices on $N = \iota \setminus \{a, b\}$ ($a \neq b$) of cross-intersecting
families $\mathcal{A}, \mathcal{B}$ have strictly positive biased measure, then $N$ is nonempty. -/
theorem nonempty_puncturedPair_of_pos_pairSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) {p_vec q_vec : ι → ℝ} {𝒜 ℬ : Set (Finset ι)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hC : 0 < biasedMeasure (fun x : ↥(puncturedPair a b) ↦ p_vec x.1)
      (pairSlice (puncturedPair a b) a 𝒜))
    (hD : 0 < biasedMeasure (fun x : ↥(puncturedPair a b) ↦ q_vec x.1)
      (pairSlice (puncturedPair a b) b ℬ)) :
    Nonempty ↥(puncturedPair a b) := by
  have hC_ne : (pairSlice (puncturedPair a b) a 𝒜).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h_eq
    rw [h_eq, biasedMeasure_empty] at hC
    exact lt_irrefl 0 hC
  have hD_ne : (pairSlice (puncturedPair a b) b ℬ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h_eq
    rw [h_eq, biasedMeasure_empty] at hD
    exact lt_irrefl 0 hD
  rcases hC_ne with ⟨R, hR⟩
  rcases hD_ne with ⟨T, hT⟩
  have hndisj : ¬ Disjoint R T := crossIntersecting_pairSlice hab hcross hR hT
  rw [Finset.not_disjoint_iff] at hndisj
  rcases hndisj with ⟨x, _, _⟩
  exact ⟨x⟩

/-! ### Explicit dimension-free stability constants -/

/-- Intermediate stability multiplier
$C_*(p, q) = \max\!\left\{1, \frac{3201\, C_{\mathrm{sd}}(p, q)}{\rho_0 (1 - \rho_0)}\right\}$
where $\rho_0 = p q / 2$. -/
def stabilityCStar (p q : ℝ) : ℝ :=
  max 1 (3201 * sdpHighDegConst p q / ((p * q / 2) * (1 - p * q / 2)))

/-- Unfolding equation for `stabilityCStar`. -/
theorem stabilityCStar_def (p q : ℝ) :
    stabilityCStar p q =
      max 1 (3201 * sdpHighDegConst p q / ((p * q / 2) * (1 - p * q / 2))) := by
  rfl

/-- Lower bound $1 \le C_*(p, q)$. -/
theorem one_le_stabilityCStar (p q : ℝ) : 1 ≤ stabilityCStar p q := by
  exact le_max_left _ _

/-- Positivity of `stabilityCStar p q`. -/
theorem stabilityCStar_pos (p q : ℝ) : 0 < stabilityCStar p q := by
  linarith [one_le_stabilityCStar p q]

/-- Second-branch bound $\frac{3201\, C_{\mathrm{sd}}(p, q)}{\rho_0 (1 - \rho_0)} \le C_*(p, q)$. -/
theorem le_stabilityCStar (p q : ℝ) :
    3201 * sdpHighDegConst p q / ((p * q / 2) * (1 - p * q / 2)) ≤ stabilityCStar p q := by
  exact le_max_right _ _

/-- Small-deficit regime threshold
$\varepsilon_0(p, q) = \min\!\left\{\frac{1}{2}, \frac{p q / 2}{2 C_*(p, q)},
\frac{\delta_0(p, q)}{C_*(p, q)}\right\}$. -/
def stabilityEps0 (p q : ℝ) : ℝ :=
  min (1 / 2)
    (min ((p * q / 2) / (2 * stabilityCStar p q)) (starAlignDelta0 p q / stabilityCStar p q))

/-- Unfolding equation for `stabilityEps0`. -/
theorem stabilityEps0_def (p q : ℝ) :
    stabilityEps0 p q =
      min (1 / 2)
        (min ((p * q / 2) / (2 * stabilityCStar p q))
          (starAlignDelta0 p q / stabilityCStar p q)) := by
  rfl

/-- Upper bound $\varepsilon_0(p, q) \le 1 / 2$. -/
theorem stabilityEps0_le_half (p q : ℝ) : stabilityEps0 p q ≤ 1 / 2 := by
  exact min_le_left _ _

/-- Positivity of `stabilityEps0 p q` for $0 < q \le p < 1/2$. -/
theorem stabilityEps0_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < stabilityEps0 p q := by
  rw [stabilityEps0_def]
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hC : 0 < stabilityCStar p q := stabilityCStar_pos p q
  have hδ0 : 0 < starAlignDelta0 p q := starAlignDelta0_pos hq hqp hp
  refine lt_min (by norm_num) (lt_min ?_ ?_)
  · positivity
  · exact div_pos hδ0 hC

/-- Explicit dimension-free stability constant
$c(p, q) = \max\!\left\{C_*(p, q) + 1, \frac{1}{\varepsilon_0(p, q)}\right\}$. -/
def stabilityConst (p q : ℝ) : ℝ :=
  max (stabilityCStar p q + 1) (1 / stabilityEps0 p q)

/-- Unfolding equation for `stabilityConst`. -/
theorem stabilityConst_def (p q : ℝ) :
    stabilityConst p q = max (stabilityCStar p q + 1) (1 / stabilityEps0 p q) := by
  rfl

/-- First-branch bound $C_*(p, q) + 1 \le c(p, q)$. -/
theorem add_one_le_stabilityConst (p q : ℝ) :
    stabilityCStar p q + 1 ≤ stabilityConst p q := by
  exact le_max_left _ _

/-- Second-branch bound $1 / \varepsilon_0(p, q) \le c(p, q)$. -/
theorem one_div_stabilityEps0_le_stabilityConst (p q : ℝ) :
    1 / stabilityEps0 p q ≤ stabilityConst p q := by
  exact le_max_right _ _

/-- Positivity of `stabilityConst p q` for $0 < q \le p < 1/2$. -/
theorem stabilityConst_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < stabilityConst p q := by
  have hpos : 0 < 1 / stabilityEps0 p q :=
    div_pos zero_lt_one (stabilityEps0_pos hq hqp hp)
  exact hpos.trans_le (one_div_stabilityEps0_le_stabilityConst p q)

end Papers.arxiv_2607_26871
