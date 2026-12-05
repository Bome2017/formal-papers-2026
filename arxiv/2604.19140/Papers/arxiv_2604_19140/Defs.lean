module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, Matija Kazalicki, Domagoj
   Vlah, "Quartic Rational Diophantine Quadruples and the Euler Surface", arXiv:2604.19140v1,
   https://arxiv.org/abs/2604.19140v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Higher-Power Diophantine Tuples and Fermat–Euler Projective Surfaces

Foundational definitions, coordinate-invariant projective predicates, classical rational benchmarks,
Jacobian smoothness, and cyclotomic projective equivalence for higher-power rational Diophantine
tuples and the Euler and Fermat–Euler surfaces in $\mathbb{P}^3$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Higher-power Diophantine $m$-tuples**:
  - `DiophantineTuple.IsPowerDiophantineTuple`,
    `DiophantineTuple.isPowerDiophantineTuple_rat_iff_exists_injective`,
    `DiophantineTuple.card_quadruple_of_pairwise_ne`,
    `DiophantineTuple.isPowerDiophantineTuple_four_of_pow`,
    `DiophantineTuple.isPowerDiophantineTuple_four_iff`.
  - Classical benchmarks and non-vacuity checks:
    `DiophantineTuple.diophantusQuadruple`,
    `DiophantineTuple.isPowerDiophantineTuple_diophantusQuadruple`,
    `DiophantineTuple.fermatQuadruple`,
    `DiophantineTuple.isPowerDiophantineTuple_fermatQuadruple`,
    `DiophantineTuple.not_isPowerDiophantineTuple_one_two_three_four`.
- **Fermat–Euler and Euler projective surfaces**:
  - `DiophantineTuple.fermatEulerPoly`, `DiophantineTuple.isHomogeneous_fermatEulerPoly`,
    `DiophantineTuple.fermatEulerSurface`, `DiophantineTuple.eulerSurface`,
    `DiophantineTuple.mem_fermatEulerSurface_mk_iff`,
    `DiophantineTuple.mem_eulerSurface_mk_iff`.
  - Scale-invariant coordinate ratios and Zariski-open nondegeneracy predicates:
    `DiophantineTuple.projRatio`, `DiophantineTuple.IsZWNonzero`,
    `DiophantineTuple.IsEulerNondeg`, `DiophantineTuple.IsFermatEulerNondeg`,
    `DiophantineTuple.isFermatEulerNondeg_four_rat_iff`.
- **Jacobian smoothness and $\mathbb{Q}(\zeta_8)$ Fermat quartic equivalence**:
  - `DiophantineTuple.isSmoothHypersurfaceForm_fermatEulerPoly`,
    `DiophantineTuple.isSmoothHypersurfaceForm_eulerPoly_rat`,
    `DiophantineTuple.eulerToFermatLinearEquiv`,
    `DiophantineTuple.eulerToFermatProjEquiv`,
    `DiophantineTuple.image_eulerToFermatProjEquiv_eulerSurface`,
    `DiophantineTuple.exists_projEquiv_eulerSurface_fermatQuartic_cyclotomicEight`.

## Source correspondence

- Andrašek, Kazalicki, and Vlah, *Quartic Rational Diophantine Quadruples and the Euler Surface*
  (`arXiv:2604.19140v1`, `main.tex`):
  - Section 1, Definition 1.1 and classical $k = 2$ quadruples (`main.tex`, lines 56–68):
    `IsPowerDiophantineTuple`, `isPowerDiophantineTuple_rat_iff_exists_injective`,
    `diophantusQuadruple`, `isPowerDiophantineTuple_diophantusQuadruple`,
    `fermatQuadruple`, `isPowerDiophantineTuple_fermatQuadruple`.
  - Section 1 (`\label{prop:euler-to-quadruple}`, `\label{eq:nondeg-euler}`), Section 2
    (`\label{prop:euler-specialization}`), and Section 3 (`\label{thm:general-euler-to-quadruple}`,
    `\label{eq:general-nondeg}`): `fermatEulerPoly`, `fermatEulerSurface`, `eulerSurface`,
    `projRatio`, `IsZWNonzero`, `IsEulerNondeg`, `IsFermatEulerNondeg`,
    `isFermatEulerNondeg_four_rat_iff`.
  - Section 2 (`main.tex`, lines 458–461) and Section 3 (`main.tex`, line 662):
    `isSmoothHypersurfaceForm_fermatEulerPoly`, `isSmoothHypersurfaceForm_eulerPoly_rat`,
    `eulerToFermatProjEquiv`, `image_eulerToFermatProjEquiv_eulerSurface`,
    `exists_projEquiv_eulerSurface_fermatQuartic_cyclotomicEight`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2604_19140.DiophantineTuple

/-! ### Part 1: Higher-power Diophantine $m$-tuples and classical benchmarks -/

section GeneralTuple

variable {R : Type*} [CommSemiring R]

/-- A finite subset `S` of a commutative semiring `R` is a *$k$-th power Diophantine $m$-tuple* if
it has cardinality `m`, contains only nonzero elements, and for every pair of distinct elements
`a, b ∈ S`, the shifted product `a * b + 1` is a `k`-th power in `R`. -/
def IsPowerDiophantineTuple (k m : ℕ) (S : Finset R) : Prop :=
  S.card = m ∧ (∀ a ∈ S, a ≠ 0) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ r : R, a * b + 1 = r ^ k

/-- Definitional unfolding of `DiophantineTuple.IsPowerDiophantineTuple`. -/
theorem isPowerDiophantineTuple_def (k m : ℕ) (S : Finset R) :
    IsPowerDiophantineTuple k m S =
      (S.card = m ∧ (∀ a ∈ S, a ≠ 0) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ r : R, a * b + 1 = r ^ k) := by
  rfl

@[simp, grind =]
theorem isPowerDiophantineTuple_iff {k m : ℕ} {S : Finset R} :
    IsPowerDiophantineTuple k m S ↔
      S.card = m ∧ (∀ a ∈ S, a ≠ 0) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ r : R, a * b + 1 = r ^ k := by
  rfl

/-- Cardinality projection for `IsPowerDiophantineTuple`. -/
theorem IsPowerDiophantineTuple.card_eq {k m : ℕ} {S : Finset R}
    (h : IsPowerDiophantineTuple k m S) : S.card = m :=
  h.1

/-- Every element of a `k`-th power Diophantine `m`-tuple is nonzero. -/
theorem IsPowerDiophantineTuple.ne_zero_of_mem {k m : ℕ} {S : Finset R}
    (h : IsPowerDiophantineTuple k m S) {a : R} (ha : a ∈ S) : a ≠ 0 :=
  h.2.1 a ha

/-- Zero does not belong to any `k`-th power Diophantine `m`-tuple. -/
theorem IsPowerDiophantineTuple.zero_notMem {k m : ℕ} {S : Finset R}
    (h : IsPowerDiophantineTuple k m S) : (0 : R) ∉ S :=
  fun h0 ↦ h.ne_zero_of_mem h0 rfl

/-- Distinct elements `a, b` of a `k`-th power Diophantine `m`-tuple satisfy `a * b + 1 = r ^ k`
for some `r : R`. -/
theorem IsPowerDiophantineTuple.exists_pow_of_ne {k m : ℕ} {S : Finset R}
    (h : IsPowerDiophantineTuple k m S) {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ r : R, a * b + 1 = r ^ k :=
  h.2.2 a ha b hb hab

end GeneralTuple

section RationalTuple

/-- Indexed-tuple characterization of rational `k`-th power Diophantine `m`-tuples: `S : Finset ℚ`
satisfies `IsPowerDiophantineTuple k m S` if and only if `S` is the image of an injective family
`a : Fin m → ℚ` of nonzero rationals such that `a i * a j + 1` is a `k`-th power in `ℚ` whenever
`i < j`. -/
theorem isPowerDiophantineTuple_rat_iff_exists_injective (k m : ℕ) (S : Finset ℚ) :
    IsPowerDiophantineTuple k m S ↔
      ∃ a : Fin m → ℚ, Function.Injective a ∧ (∀ i, a i ≠ 0) ∧ Finset.univ.image a = S ∧
        ∀ i j : Fin m, i < j → ∃ r : ℚ, a i * a j + 1 = r ^ k := by
  constructor
  · intro h
    let e : Fin m ≃ S := (S.equivFinOfCardEq h.card_eq).symm
    refine ⟨fun i ↦ (e i : ℚ), Subtype.val_injective.comp e.injective,
      fun i ↦ h.ne_zero_of_mem (e i).2, ?_, fun i j hij ↦ ?_⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    · exact h.exists_pow_of_ne (e i).2 (e j).2
        ((Subtype.val_injective.comp e.injective).ne hij.ne)
  · rintro ⟨a, hinj, hnz, rfl, hpow⟩
    refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
      ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hnz i
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg a h)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hpow i j hlt
      · exact (hij rfl).elim
      · obtain ⟨r, hr⟩ := hpow j i hgt
        exact ⟨r, by rwa [mul_comm]⟩

/-- Four pairwise distinct rational numbers form a `Finset ℚ` of cardinality `4`. -/
theorem card_quadruple_of_pairwise_ne {a b c d : ℚ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset ℚ).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma card_insert_three_le (x y z : ℚ) : ({x, y, z} : Finset ℚ).card ≤ 3 := by
  have h1 : ({x, y, z} : Finset ℚ).card ≤ ({y, z} : Finset ℚ).card + 1 := Finset.card_insert_le x _
  have h2 : ({y, z} : Finset ℚ).card ≤ ({z} : Finset ℚ).card + 1 := Finset.card_insert_le y _
  rw [Finset.card_singleton] at h2
  omega

private lemma pairwise_ne_of_card_quadruple_eq_four {a b c d : ℚ}
    (hcard : ({a, b, c, d} : Finset ℚ).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have ha_notMem : a ∉ ({b, c, d} : Finset ℚ) := by
    intro hmem
    have heq : ({a, b, c, d} : Finset ℚ) = {b, c, d} := Finset.insert_eq_of_mem hmem
    rw [heq] at hcard
    have hle := card_insert_three_le b c d
    omega
  have hb_notMem : b ∉ ({c, d} : Finset ℚ) := by
    intro hmem
    have heq : ({b, c, d} : Finset ℚ) = {c, d} := Finset.insert_eq_of_mem hmem
    have hcard' : ({a, b, c, d} : Finset ℚ).card = ({a, c, d} : Finset ℚ).card := by rw [heq]
    have hle := card_insert_three_le a c d
    omega
  have hc_notMem : c ∉ ({d} : Finset ℚ) := by
    intro hmem
    have heq : ({c, d} : Finset ℚ) = {d} := Finset.insert_eq_of_mem hmem
    have hcard' : ({a, b, c, d} : Finset ℚ).card = ({a, b, d} : Finset ℚ).card := by rw [heq]
    have hle := card_insert_three_le a b d
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_notMem hb_notMem hc_notMem
  exact ⟨ha_notMem.1, ha_notMem.2.1, ha_notMem.2.2, hb_notMem.1, hb_notMem.2, hc_notMem⟩

/-- Explicit `k`-th power witnesses for the six pairwise shifted products of four pairwise distinct
nonzero rationals `a, b, c, d` certify `IsPowerDiophantineTuple k 4 {a, b, c, d}`. -/
theorem isPowerDiophantineTuple_four_of_pow {k : ℕ} {a b c d r s t u v w : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hr : a * b + 1 = r ^ k) (hs : a * c + 1 = s ^ k) (ht : b * c + 1 = t ^ k)
    (hu : a * d + 1 = u ^ k) (hv : b * d + 1 = v ^ k) (hw : c * d + 1 = w ^ k) :
    IsPowerDiophantineTuple k 4 ({a, b, c, d} : Finset ℚ) := by
  refine ⟨card_quadruple_of_pairwise_ne hab hac had hbc hbd hcd, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨r, hr⟩
    · exact ⟨s, hs⟩
    · exact ⟨u, hu⟩
    · exact ⟨r, by rwa [mul_comm]⟩
    · exact (hxy rfl).elim
    · exact ⟨t, ht⟩
    · exact ⟨v, hv⟩
    · exact ⟨s, by rwa [mul_comm]⟩
    · exact ⟨t, by rwa [mul_comm]⟩
    · exact (hxy rfl).elim
    · exact ⟨w, hw⟩
    · exact ⟨u, by rwa [mul_comm]⟩
    · exact ⟨v, by rwa [mul_comm]⟩
    · exact ⟨w, by rwa [mul_comm]⟩
    · exact (hxy rfl).elim

/-- Full characterization of `IsPowerDiophantineTuple k 4 {a, b, c, d}` over `ℚ` in terms of
nonvanishing, pairwise distinctness, and `k`-th power solvability of the six shifted products. -/
theorem isPowerDiophantineTuple_four_iff {k : ℕ} {a b c d : ℚ} :
    IsPowerDiophantineTuple k 4 ({a, b, c, d} : Finset ℚ) ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        (∃ r : ℚ, a * b + 1 = r ^ k) ∧ (∃ s : ℚ, a * c + 1 = s ^ k) ∧
        (∃ t : ℚ, b * c + 1 = t ^ k) ∧ (∃ u : ℚ, a * d + 1 = u ^ k) ∧
        (∃ v : ℚ, b * d + 1 = v ^ k) ∧ (∃ w : ℚ, c * d + 1 = w ^ k) := by
  constructor
  · intro h
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := pairwise_ne_of_card_quadruple_eq_four h.card_eq
    have mem_a : a ∈ ({a, b, c, d} : Finset ℚ) := by simp
    have mem_b : b ∈ ({a, b, c, d} : Finset ℚ) := by simp
    have mem_c : c ∈ ({a, b, c, d} : Finset ℚ) := by simp
    have mem_d : d ∈ ({a, b, c, d} : Finset ℚ) := by simp
    exact ⟨h.ne_zero_of_mem mem_a, h.ne_zero_of_mem mem_b,
      h.ne_zero_of_mem mem_c, h.ne_zero_of_mem mem_d,
      hab, hac, had, hbc, hbd, hcd,
      h.exists_pow_of_ne mem_a mem_b hab, h.exists_pow_of_ne mem_a mem_c hac,
      h.exists_pow_of_ne mem_b mem_c hbc, h.exists_pow_of_ne mem_a mem_d had,
      h.exists_pow_of_ne mem_b mem_d hbd, h.exists_pow_of_ne mem_c mem_d hcd⟩
  · rintro ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
    exact isPowerDiophantineTuple_four_of_pow ha hb hc hd hab hac had hbc hbd hcd
      hr hs ht hu hv hw

/-- Diophantus's classical rational Diophantine quadruple `{1/16, 33/16, 17/4, 105/16}`. -/
def diophantusQuadruple : Finset ℚ :=
  {1 / 16, 33 / 16, 17 / 4, 105 / 16}

/-- Definitional unfolding of `DiophantineTuple.diophantusQuadruple`. -/
theorem diophantusQuadruple_def :
    diophantusQuadruple = {1 / 16, 33 / 16, 17 / 4, 105 / 16} := by
  rfl

/-- Diophantus's quadruple `{1/16, 33/16, 17/4, 105/16}` is a rational Diophantine quadruple
(`k = 2`, `m = 4`). -/
theorem isPowerDiophantineTuple_diophantusQuadruple :
    IsPowerDiophantineTuple 2 4 diophantusQuadruple := by
  rw [diophantusQuadruple_def]
  exact isPowerDiophantineTuple_four_of_pow
    (r := 17 / 16) (s := 9 / 8) (t := 25 / 8) (u := 19 / 16) (v := 61 / 16) (w := 43 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fermat's classical integer Diophantine quadruple `{1, 3, 8, 120}` viewed in `ℚ`. -/
def fermatQuadruple : Finset ℚ :=
  {1, 3, 8, 120}

/-- Definitional unfolding of `DiophantineTuple.fermatQuadruple`. -/
theorem fermatQuadruple_def :
    fermatQuadruple = {1, 3, 8, 120} := by
  rfl

/-- Fermat's quadruple `{1, 3, 8, 120}` is a rational Diophantine quadruple (`k = 2`, `m = 4`). -/
theorem isPowerDiophantineTuple_fermatQuadruple :
    IsPowerDiophantineTuple 2 4 fermatQuadruple := by
  rw [fermatQuadruple_def]
  exact isPowerDiophantineTuple_four_of_pow
    (r := 2) (s := 3) (t := 5) (u := 11) (v := 19) (w := 31)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma three_dvd_of_sq_eq_three_mul {a b : ℕ} (h : a ^ 2 = 3 * b ^ 2) : 3 ∣ a := by
  have hmod : (a % 3) ^ 2 % 3 = 0 := by
    rw [← Nat.pow_mod, h, Nat.mul_mod_right]
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hrem : a % 3 = 0 := by
    interval_cases a % 3
    · rfl
    · norm_num at hmod
    · norm_num at hmod
  exact Nat.dvd_of_mod_eq_zero hrem

/-- Negative sanity check: `{1, 2, 3, 4}` is not a rational Diophantine quadruple (`k = 2`,
`m = 4`), since `1 * 2 + 1 = 3` is not a square in `ℚ`. -/
theorem not_isPowerDiophantineTuple_one_two_three_four :
    ¬ IsPowerDiophantineTuple 2 4 ({1, 2, 3, 4} : Finset ℚ) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_pow_of_ne (a := 1) (b := 2) (by simp) (by simp) (by norm_num)
  have hr3 : r ^ 2 = 3 := by linear_combination -hr
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by
    have hdiv : ((r.num : ℚ) / r.den) ^ 2 = 3 := by rwa [r.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hdiv
    linear_combination hdiv
  have hz : r.num ^ 2 = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hnat : r.num.natAbs ^ 2 = 3 * r.den ^ 2 := by
    have habs : (r.num.natAbs : ℤ) ^ 2 = 3 * (r.den : ℤ) ^ 2 := by
      rwa [Int.natAbs_pow_two]
    exact_mod_cast habs
  obtain ⟨m, hm⟩ := three_dvd_of_sq_eq_three_mul hnat
  have hden_sq : r.den ^ 2 = 3 * m ^ 2 := by
    rw [hm] at hnat
    ring_nf at hnat
    omega
  have hdvd_den : 3 ∣ r.den := three_dvd_of_sq_eq_three_mul hden_sq
  have hdvd_gcd : 3 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨m, hm⟩ hdvd_den
  rw [r.reduced.gcd_eq_one] at hdvd_gcd
  omega

end RationalTuple

/-! ### Part 2: Fermat–Euler and Euler projective hypersurfaces and open loci -/

section FermatEulerPoly

/-- The degree-`k` Fermat–Euler homogeneous polynomial `X_0^k + X_1^k - (X_2^k + X_3^k)` in four
variables over a commutative ring `R`. -/
noncomputable def fermatEulerPoly {R : Type*} [CommRing R] (k : ℕ) : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 ^ k + MvPolynomial.X 1 ^ k - (MvPolynomial.X 2 ^ k + MvPolynomial.X 3 ^ k)

/-- Definitional unfolding of `DiophantineTuple.fermatEulerPoly`. -/
theorem fermatEulerPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    fermatEulerPoly (R := R) k =
      MvPolynomial.X 0 ^ k + MvPolynomial.X 1 ^ k -
        (MvPolynomial.X 2 ^ k + MvPolynomial.X 3 ^ k) := by
  rfl

@[simp, grind =]
theorem eval_fermatEulerPoly {R : Type*} [CommRing R] (k : ℕ) (v : Fin 4 → R) :
    MvPolynomial.eval v (fermatEulerPoly k) = v 0 ^ k + v 1 ^ k - (v 2 ^ k + v 3 ^ k) := by
  simp [fermatEulerPoly_def]

/-- `fermatEulerPoly k` is homogeneous of degree `k`. -/
theorem isHomogeneous_fermatEulerPoly {R : Type*} [CommRing R] (k : ℕ) :
    (fermatEulerPoly (R := R) k).IsHomogeneous k := by
  rw [fermatEulerPoly_def]
  exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 4) k).add
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 4) k)).sub
    ((MvPolynomial.isHomogeneous_X_pow (2 : Fin 4) k).add
      (MvPolynomial.isHomogeneous_X_pow (3 : Fin 4) k))

end FermatEulerPoly

section SurfacesAndOpenLoci

/-- The degree-`k` Fermat–Euler projective surface `X^k + Y^k = Z^k + W^k` in `ℙ K (Fin 4 → K)`. -/
noncomputable def fermatEulerSurface (K : Type*) [Field K] (k : ℕ) : Set (ℙ K (Fin 4 → K)) :=
  (fermatEulerPoly k).hypersurfaceLocus

/-- Definitional unfolding of `DiophantineTuple.fermatEulerSurface`. -/
theorem fermatEulerSurface_def (K : Type*) [Field K] (k : ℕ) :
    fermatEulerSurface K k = (fermatEulerPoly k).hypersurfaceLocus := by
  rfl

/-- The classical quartic Euler projective surface `X^4 + Y^4 = Z^4 + W^4` in `ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSurface (K : Type*) [Field K] : Set (ℙ K (Fin 4 → K)) :=
  fermatEulerSurface K 4

/-- Definitional unfolding of `DiophantineTuple.eulerSurface`. -/
theorem eulerSurface_def (K : Type*) [Field K] :
    eulerSurface K = fermatEulerSurface K 4 := by
  rfl

variable {K : Type*} [Field K]

@[simp, grind =]
theorem mem_fermatEulerSurface_mk_iff {k : ℕ} (v : Fin 4 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ fermatEulerSurface K k ↔
      v 0 ^ k + v 1 ^ k = v 2 ^ k + v 3 ^ k := by
  rw [fermatEulerSurface_def,
    MvPolynomial.mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatEulerPoly k) v hv,
    eval_fermatEulerPoly, sub_eq_zero]

/-- Representative characterization of membership in `fermatEulerSurface K k`. -/
theorem mem_fermatEulerSurface_iff_rep {k : ℕ} (p : ℙ K (Fin 4 → K)) :
    p ∈ fermatEulerSurface K k ↔ p.rep 0 ^ k + p.rep 1 ^ k = p.rep 2 ^ k + p.rep 3 ^ k := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_fermatEulerSurface_mk_iff p.rep p.rep_ne_zero

@[simp, grind =]
theorem mem_eulerSurface_mk_iff (v : Fin 4 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ eulerSurface K ↔ v 0 ^ 4 + v 1 ^ 4 = v 2 ^ 4 + v 3 ^ 4 := by
  rw [eulerSurface_def, mem_fermatEulerSurface_mk_iff]

/-- Representative characterization of membership in `eulerSurface K`. -/
theorem mem_eulerSurface_iff_rep (p : ℙ K (Fin 4 → K)) :
    p ∈ eulerSurface K ↔ p.rep 0 ^ 4 + p.rep 1 ^ 4 = p.rep 2 ^ 4 + p.rep 3 ^ 4 := by
  rw [eulerSurface_def, mem_fermatEulerSurface_iff_rep]

/-- Scale-invariant homogeneous coordinate ratio `p_i / p_j` of a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def projRatio (i j : Fin 4) (p : ℙ K (Fin 4 → K)) : K :=
  p.rep i / p.rep j

/-- Definitional unfolding of `DiophantineTuple.projRatio`. -/
theorem projRatio_def (i j : Fin 4) (p : ℙ K (Fin 4 → K)) :
    projRatio i j p = p.rep i / p.rep j := by
  rfl

private lemma exists_unit_mk_rep_apply (v : Fin 4 → K) (hv : v ≠ 0) :
    ∃ c : Kˣ, ∀ idx : Fin 4, (Projectivization.mk K v hv).rep idx = (c : K) * v idx := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨c, fun idx ↦ by simpa [Units.smul_def] using (congrFun hc idx).symm⟩

@[simp, grind =]
theorem projRatio_mk (i j : Fin 4) (v : Fin 4 → K) (hv : v ≠ 0) :
    projRatio i j (Projectivization.mk K v hv) = v i / v j := by
  rw [projRatio_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep i, hrep j, mul_div_mul_left _ _ c.ne_zero]

/-- Zariski-open condition `Z * W ≠ 0` (coordinates `2` and `3` nonzero) on `ℙ K (Fin 4 → K)`. -/
def IsZWNonzero (p : ℙ K (Fin 4 → K)) : Prop :=
  p.rep 2 * p.rep 3 ≠ 0

/-- Definitional unfolding of `DiophantineTuple.IsZWNonzero`. -/
theorem isZWNonzero_def (p : ℙ K (Fin 4 → K)) :
    IsZWNonzero p = (p.rep 2 * p.rep 3 ≠ 0) := by
  rfl

@[simp, grind =]
theorem isZWNonzero_mk_iff (v : Fin 4 → K) (hv : v ≠ 0) :
    IsZWNonzero (Projectivization.mk K v hv) ↔ v 2 * v 3 ≠ 0 := by
  rw [isZWNonzero_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep 2, hrep 3,
    show (c : K) * v 2 * ((c : K) * v 3) = ((c : K) * (c : K)) * (v 2 * v 3) by ring,
    ne_eq, mul_eq_zero, or_iff_right (mul_ne_zero c.ne_zero c.ne_zero)]

/-- For `p` satisfying `IsZWNonzero p`, the homogeneous coordinate `Z` (`p.rep 2`) is nonzero. -/
theorem IsZWNonzero.rep_two_ne_zero {p : ℙ K (Fin 4 → K)} (hp : IsZWNonzero p) :
    p.rep 2 ≠ 0 :=
  left_ne_zero_of_mul hp

/-- For `p` satisfying `IsZWNonzero p`, the homogeneous coordinate `W` (`p.rep 3`) is nonzero. -/
theorem IsZWNonzero.rep_three_ne_zero {p : ℙ K (Fin 4 → K)} (hp : IsZWNonzero p) :
    p.rep 3 ≠ 0 :=
  right_ne_zero_of_mul hp

/-- For `p` satisfying `IsZWNonzero p`, the coordinate ratio `W / Z` (`projRatio 3 2 p`) is
nonzero. -/
theorem IsZWNonzero.projRatio_three_two_ne_zero {p : ℙ K (Fin 4 → K)} (hp : IsZWNonzero p) :
    projRatio 3 2 p ≠ 0 :=
  div_ne_zero hp.rep_three_ne_zero hp.rep_two_ne_zero

/-- For `p` satisfying `IsZWNonzero p`, the coordinate ratio `Z / W` (`projRatio 2 3 p`) is
nonzero. -/
theorem IsZWNonzero.projRatio_two_three_ne_zero {p : ℙ K (Fin 4 → K)} (hp : IsZWNonzero p) :
    projRatio 2 3 p ≠ 0 :=
  div_ne_zero hp.rep_two_ne_zero hp.rep_three_ne_zero

/-- Zariski-open nondegeneracy condition
`X * Y * Z * W * (X^2 - Y^2) * (X^2 - W^2) * (Y^2 - W^2) ≠ 0` on `ℙ K (Fin 4 → K)` governing
quartic Diophantine quadruples from the Euler surface. -/
def IsEulerNondeg (p : ℙ K (Fin 4 → K)) : Prop :=
  p.rep 0 * p.rep 1 * p.rep 2 * p.rep 3 *
    (p.rep 0 ^ 2 - p.rep 1 ^ 2) * (p.rep 0 ^ 2 - p.rep 3 ^ 2) *
    (p.rep 1 ^ 2 - p.rep 3 ^ 2) ≠ 0

/-- Definitional unfolding of `DiophantineTuple.IsEulerNondeg`. -/
theorem isEulerNondeg_def (p : ℙ K (Fin 4 → K)) :
    IsEulerNondeg p =
      (p.rep 0 * p.rep 1 * p.rep 2 * p.rep 3 *
        (p.rep 0 ^ 2 - p.rep 1 ^ 2) * (p.rep 0 ^ 2 - p.rep 3 ^ 2) *
        (p.rep 1 ^ 2 - p.rep 3 ^ 2) ≠ 0) := by
  rfl

@[simp, grind =]
theorem isEulerNondeg_mk_iff (v : Fin 4 → K) (hv : v ≠ 0) :
    IsEulerNondeg (Projectivization.mk K v hv) ↔
      v 0 * v 1 * v 2 * v 3 * (v 0 ^ 2 - v 1 ^ 2) * (v 0 ^ 2 - v 3 ^ 2) *
        (v 1 ^ 2 - v 3 ^ 2) ≠ 0 := by
  rw [isEulerNondeg_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep 0, hrep 1, hrep 2, hrep 3]
  have hscale :
      (c : K) * v 0 * ((c : K) * v 1) * ((c : K) * v 2) * ((c : K) * v 3) *
          (((c : K) * v 0) ^ 2 - ((c : K) * v 1) ^ 2) *
          (((c : K) * v 0) ^ 2 - ((c : K) * v 3) ^ 2) *
          (((c : K) * v 1) ^ 2 - ((c : K) * v 3) ^ 2) =
        (c : K) ^ 10 *
          (v 0 * v 1 * v 2 * v 3 * (v 0 ^ 2 - v 1 ^ 2) * (v 0 ^ 2 - v 3 ^ 2) *
            (v 1 ^ 2 - v 3 ^ 2)) := by
    ring
  rw [hscale, ne_eq, mul_eq_zero, or_iff_right (pow_ne_zero 10 c.ne_zero)]

/-- Every point satisfying `IsEulerNondeg` lies in the open locus `IsZWNonzero`. -/
theorem IsEulerNondeg.isZWNonzero {p : ℙ K (Fin 4 → K)} (hp : IsEulerNondeg p) :
    IsZWNonzero p := by
  rw [isEulerNondeg_def] at hp
  rw [isZWNonzero_def]
  intro hzw
  rcases mul_eq_zero.mp hzw with h2 | h3
  · exact hp (by simp [h2])
  · exact hp (by simp [h3])

/-- Degree-`k` Zariski-open nondegeneracy condition
`X * Y * Z * W * (X^k - Y^k) * (X^k - W^k) * (Y^k - W^k) ≠ 0` on `ℙ K (Fin 4 → K)` governing
`k`-th power Diophantine quadruples from the Fermat–Euler surface. -/
def IsFermatEulerNondeg (k : ℕ) (p : ℙ K (Fin 4 → K)) : Prop :=
  p.rep 0 * p.rep 1 * p.rep 2 * p.rep 3 *
    (p.rep 0 ^ k - p.rep 1 ^ k) * (p.rep 0 ^ k - p.rep 3 ^ k) *
    (p.rep 1 ^ k - p.rep 3 ^ k) ≠ 0

/-- Definitional unfolding of `DiophantineTuple.IsFermatEulerNondeg`. -/
theorem isFermatEulerNondeg_def (k : ℕ) (p : ℙ K (Fin 4 → K)) :
    IsFermatEulerNondeg k p =
      (p.rep 0 * p.rep 1 * p.rep 2 * p.rep 3 *
        (p.rep 0 ^ k - p.rep 1 ^ k) * (p.rep 0 ^ k - p.rep 3 ^ k) *
        (p.rep 1 ^ k - p.rep 3 ^ k) ≠ 0) := by
  rfl

@[simp, grind =]
theorem isFermatEulerNondeg_mk_iff {k : ℕ} (v : Fin 4 → K) (hv : v ≠ 0) :
    IsFermatEulerNondeg k (Projectivization.mk K v hv) ↔
      v 0 * v 1 * v 2 * v 3 * (v 0 ^ k - v 1 ^ k) * (v 0 ^ k - v 3 ^ k) *
        (v 1 ^ k - v 3 ^ k) ≠ 0 := by
  rw [isFermatEulerNondeg_def]
  obtain ⟨c, hrep⟩ := exists_unit_mk_rep_apply v hv
  rw [hrep 0, hrep 1, hrep 2, hrep 3]
  have hsub (x y : K) : ((c : K) * x) ^ k - ((c : K) * y) ^ k = (c : K) ^ k * (x ^ k - y ^ k) := by
    rw [mul_pow, mul_pow, ← mul_sub]
  rw [hsub (v 0) (v 1), hsub (v 0) (v 3), hsub (v 1) (v 3)]
  have hscale :
      (c : K) * v 0 * ((c : K) * v 1) * ((c : K) * v 2) * ((c : K) * v 3) *
          ((c : K) ^ k * (v 0 ^ k - v 1 ^ k)) * ((c : K) ^ k * (v 0 ^ k - v 3 ^ k)) *
          ((c : K) ^ k * (v 1 ^ k - v 3 ^ k)) =
        ((c : K) ^ 4 * ((c : K) ^ k) ^ 3) *
          (v 0 * v 1 * v 2 * v 3 * (v 0 ^ k - v 1 ^ k) * (v 0 ^ k - v 3 ^ k) *
            (v 1 ^ k - v 3 ^ k)) := by
    ring
  rw [hscale, ne_eq, mul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero 4 c.ne_zero) (pow_ne_zero 3 (pow_ne_zero k c.ne_zero)))]

/-- Every point satisfying `IsFermatEulerNondeg k` lies in the open locus `IsZWNonzero`. -/
theorem IsFermatEulerNondeg.isZWNonzero {k : ℕ} {p : ℙ K (Fin 4 → K)}
    (hp : IsFermatEulerNondeg k p) : IsZWNonzero p := by
  rw [isFermatEulerNondeg_def] at hp
  rw [isZWNonzero_def]
  intro hzw
  rcases mul_eq_zero.mp hzw with h2 | h3
  · exact hp (by simp [h2])
  · exact hp (by simp [h3])

private lemma rat_pow_four_sub_eq_zero_iff (x y : ℚ) :
    x ^ 4 - y ^ 4 = 0 ↔ x ^ 2 - y ^ 2 = 0 := by
  have hfac : x ^ 4 - y ^ 4 = (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) := by ring
  rw [hfac, mul_eq_zero]
  refine ⟨fun h ↦ h.elim id fun hsum ↦ ?_, Or.inl⟩
  have hx_le : x ^ 2 ≤ 0 := by
    calc
      x ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
      _ = 0 := hsum
  have hx0 : x ^ 2 = 0 := le_antisymm hx_le (sq_nonneg x)
  have hy0 : y ^ 2 = 0 := by
    rw [hx0, zero_add] at hsum
    exact hsum
  rw [hx0, hy0, sub_self]

/-- Over `ℚ`, the degree-`4` Fermat–Euler nondegeneracy condition `IsFermatEulerNondeg 4` coincides
with `IsEulerNondeg`, since `x^2 + y^2 = 0` in `ℚ` forces `x = y = 0`. -/
theorem isFermatEulerNondeg_four_rat_iff (p : ℙ ℚ (Fin 4 → ℚ)) :
    IsFermatEulerNondeg 4 p ↔ IsEulerNondeg p := by
  rw [isFermatEulerNondeg_def, isEulerNondeg_def]
  refine not_congr ?_
  simp only [mul_eq_zero, rat_pow_four_sub_eq_zero_iff]

end SurfacesAndOpenLoci

/-! ### Part 3: Jacobian smoothness and $\mathbb{Q}(\zeta_8)$ equivalence with the Fermat quartic -/

section SmoothnessAndEquiv

/-- Over any field `K` in which `(k : K) ≠ 0`, the Fermat–Euler polynomial `fermatEulerPoly k` cuts
out a Jacobian-smooth hypersurface of degree `k` in `ℙ K (Fin 4 → K)`. -/
theorem isSmoothHypersurfaceForm_fermatEulerPoly {K : Type*} [Field K] {k : ℕ}
    (hk : (k : K) ≠ 0) :
    MvPolynomial.IsSmoothHypersurfaceForm k (fermatEulerPoly (R := K) k) := by
  classical
  rw [MvPolynomial.isSmoothHypersurfaceForm_iff_forall_exists_pderiv_ne_zero hk]
  refine ⟨isHomogeneous_fermatEulerPoly k, fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine ⟨i, ?_⟩
  rw [fermatEulerPoly_def, map_sub, map_add, map_add]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0),
      mul_one, mul_zero, add_zero, sub_zero, map_mul, map_natCast, map_pow, MvPolynomial.eval_X]
    exact mul_ne_zero hk (pow_ne_zero _ hi)
  · simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1),
      mul_one, mul_zero, zero_add, add_zero, sub_zero, map_mul, map_natCast, map_pow,
      MvPolynomial.eval_X]
    exact mul_ne_zero hk (pow_ne_zero _ hi)
  · simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2),
      mul_one, mul_zero, add_zero, zero_sub, map_neg, map_mul, map_natCast, map_pow,
      MvPolynomial.eval_X]
    exact neg_ne_zero.mpr (mul_ne_zero hk (pow_ne_zero _ hi))
  · simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 3),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 3),
      mul_one, mul_zero, add_zero, zero_add, zero_sub, map_neg, map_mul, map_natCast, map_pow,
      MvPolynomial.eval_X]
    exact neg_ne_zero.mpr (mul_ne_zero hk (pow_ne_zero _ hi))

/-- Over `ℚ`, the quartic Euler polynomial `fermatEulerPoly 4` cuts out a smooth quartic surface in
`ℙ ℚ (Fin 4 → ℚ)`. -/
theorem isSmoothHypersurfaceForm_eulerPoly_rat :
    MvPolynomial.IsSmoothHypersurfaceForm 4 (fermatEulerPoly (R := ℚ) 4) :=
  isSmoothHypersurfaceForm_fermatEulerPoly (by norm_num)

/-- Diagonal `K`-linear automorphism `(X, Y, Z, W) ↦ (X, Y, ζ Z, ζ W)` of `Fin 4 → K` for a
nonzero scalar `ζ ∈ K`. -/
def eulerToFermatLinearEquiv {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0) :
    (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) where
  toFun v := ![v 0, v 1, ζ * v 2, ζ * v 3]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_left_comm]
  invFun v := ![v 0, v 1, ζ⁻¹ * v 2, ζ⁻¹ * v 3]
  left_inv v := by
    ext i
    fin_cases i <;> simp [inv_mul_cancel_left₀ hζ]
  right_inv v := by
    ext i
    fin_cases i <;> simp [mul_inv_cancel_left₀ hζ]

@[simp, grind =]
theorem eulerToFermatLinearEquiv_apply {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0)
    (v : Fin 4 → K) :
    eulerToFermatLinearEquiv ζ hζ v = ![v 0, v 1, ζ * v 2, ζ * v 3] := by
  rfl

@[simp, grind =]
theorem eulerToFermatLinearEquiv_symm_apply {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0)
    (v : Fin 4 → K) :
    (eulerToFermatLinearEquiv ζ hζ).symm v = ![v 0, v 1, ζ⁻¹ * v 2, ζ⁻¹ * v 3] := by
  rfl

/-- Scaling the last two coordinates of a nonzero vector `v : Fin 4 → K` by `c ≠ 0` preserves
nonvanishing. -/
theorem eulerToFermatVec_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {v : Fin 4 → K}
    (hv : v ≠ 0) : (![v 0, v 1, c * v 2, c * v 3] : Fin 4 → K) ≠ 0 := by
  intro h0
  apply hv
  ext i
  fin_cases i
  · exact congrFun h0 0
  · exact congrFun h0 1
  · exact (mul_eq_zero.mp (congrFun h0 2)).resolve_left hc
  · exact (mul_eq_zero.mp (congrFun h0 3)).resolve_left hc

/-- Projective linear automorphism `[X : Y : Z : W] ↦ [X : Y : ζ Z : ζ W]` of `ℙ K (Fin 4 → K)`
induced by `eulerToFermatLinearEquiv ζ hζ`. -/
def eulerToFermatProjEquiv {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0) :
    ℙ K (Fin 4 → K) ≃ ℙ K (Fin 4 → K) where
  toFun := Projectivization.map (eulerToFermatLinearEquiv ζ hζ).toLinearMap
    (eulerToFermatLinearEquiv ζ hζ).injective
  invFun := Projectivization.map (eulerToFermatLinearEquiv ζ hζ).symm.toLinearMap
    (eulerToFermatLinearEquiv ζ hζ).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [Projectivization.map_mk]
      simp_rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [Projectivization.map_mk]
      simp_rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- Definitional characterization of `eulerToFermatProjEquiv` on projective points via
`Projectivization.map`. -/
theorem eulerToFermatProjEquiv_def {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0)
    (p : ℙ K (Fin 4 → K)) :
    eulerToFermatProjEquiv ζ hζ p =
      Projectivization.map (eulerToFermatLinearEquiv ζ hζ).toLinearMap
        (eulerToFermatLinearEquiv ζ hζ).injective p := by
  rfl

@[simp, grind =]
theorem eulerToFermatProjEquiv_apply_mk {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0)
    (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerToFermatProjEquiv ζ hζ (Projectivization.mk K v hv) =
      Projectivization.mk K ![v 0, v 1, ζ * v 2, ζ * v 3]
        (eulerToFermatVec_ne_zero hζ hv) := by
  rfl

@[simp, grind =]
theorem eulerToFermatProjEquiv_symm_apply_mk {K : Type*} [Field K] (ζ : K) (hζ : ζ ≠ 0)
    (v : Fin 4 → K) (hv : v ≠ 0) :
    (eulerToFermatProjEquiv ζ hζ).symm (Projectivization.mk K v hv) =
      Projectivization.mk K ![v 0, v 1, ζ⁻¹ * v 2, ζ⁻¹ * v 3]
        (eulerToFermatVec_ne_zero (inv_ne_zero hζ) hv) := by
  rfl

/-- When `ζ ^ 4 = -1`, `eulerToFermatProjEquiv ζ hζ` carries a point `p ∈ ℙ K (Fin 4 → K)` into the
Fermat quartic hypersurface `X^4 + Y^4 + Z^4 + W^4 = 0` if and only if `p ∈ eulerSurface K`. -/
theorem eulerToFermatProjEquiv_mem_fermatPoly_iff {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = -1) (p : ℙ K (Fin 4 → K)) :
    eulerToFermatProjEquiv ζ hζ p ∈
        (MvPolynomial.fermatPoly (R := K) 4 4).hypersurfaceLocus ↔
      p ∈ eulerSurface K := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [eulerToFermatProjEquiv_apply_mk,
      MvPolynomial.mk_mem_hypersurfaceLocus_iff (MvPolynomial.isHomogeneous_fermatPoly 4 4),
      MvPolynomial.eval_fermatPoly, Fin.sum_univ_four, mem_eulerSurface_mk_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, hζ4]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Whenever `ζ ^ 4 = -1` in `K`, the projective equivalence `eulerToFermatProjEquiv ζ hζ` maps the
Euler surface `eulerSurface K` bijectively onto the Fermat quartic hypersurface
`(MvPolynomial.fermatPoly 4 4).hypersurfaceLocus`. -/
theorem image_eulerToFermatProjEquiv_eulerSurface {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = -1) :
    eulerToFermatProjEquiv ζ hζ '' eulerSurface K =
      (MvPolynomial.fermatPoly (R := K) 4 4).hypersurfaceLocus := by
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (eulerToFermatProjEquiv_mem_fermatPoly_iff hζ hζ4 p).mpr hp
  · intro hq
    exact ⟨(eulerToFermatProjEquiv ζ hζ).symm q,
      (eulerToFermatProjEquiv_mem_fermatPoly_iff hζ hζ4 _).mp (by simpa using hq),
      (eulerToFermatProjEquiv ζ hζ).apply_symm_apply q⟩

/-- Over the 8th cyclotomic field `CyclotomicField 8 ℚ = ℚ(ζ₈)`, there exists a primitive 8th root
of unity `ζ` (`ζ ^ 4 = -1`) for which the projective linear automorphism
`eulerToFermatProjEquiv ζ hζ` maps the Euler surface `eulerSurface (CyclotomicField 8 ℚ)` onto the
Fermat quartic hypersurface `X^4 + Y^4 + Z^4 + W^4 = 0`. -/
theorem exists_projEquiv_eulerSurface_fermatQuartic_cyclotomicEight :
    ∃ (ζ : CyclotomicField 8 ℚ) (hζ : ζ ≠ 0),
      IsPrimitiveRoot ζ 8 ∧ ζ ^ 4 = -1 ∧
        eulerToFermatProjEquiv ζ hζ '' eulerSurface (CyclotomicField 8 ℚ) =
          (MvPolynomial.fermatPoly (R := CyclotomicField 8 ℚ) 4 4).hypersurfaceLocus := by
  have : NeZero (Nat.cast 8 : ℚ) := ⟨by norm_num⟩
  obtain ⟨ζ, hζ_prim⟩ :=
    (CyclotomicField.isCyclotomicExtension 8 ℚ).exists_isPrimitiveRoot
      (Set.mem_singleton 8) (by decide : 8 ≠ 0)
  have hζ : ζ ≠ 0 := hζ_prim.ne_zero (by decide : 8 ≠ 0)
  have hsq : (ζ ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hζ_prim.pow_eq_one
  have hζ4 : ζ ^ 4 = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ by
      have hdvd : 8 ∣ 4 := hζ_prim.dvd_of_pow_eq_one 4 h1
      omega
  exact ⟨ζ, hζ, hζ_prim, hζ4, image_eulerToFermatProjEquiv_eulerSurface hζ hζ4⟩

end SmoothnessAndEquiv

end Papers.arxiv_2604_19140.DiophantineTuple
