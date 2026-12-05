module

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Mathlib.FieldTheory.Finite.Basic


/-!
# Cryptographic Power Functions, Differential Spectra, and $\mathbb{F}_{q^2}$ Preliminaries

Foundational definitions and preliminary lemmas for the differential uniformity and differential
spectrum of power functions over finite fields, together with the quadratic extension
$\mathbb{F}_{q^2}$ ($q = 2^m$) subfield and unit-circle infrastructure and the Frobenius-square
characterization of $u^q = u^2$ from Haode Yan and Kangquan Li, *A class of locally differentially
$4$-uniform power functions with Niho exponents* (`arXiv:2604.13967v1`).

## Main declarations

- Canonical differential uniformity (`Function.diffTableCount`, `Function.differentialUniformity`,
  `Function.IsDiffUniform`, `Function.IsAPN` from
  `PaperLib.FieldTheory.Finite.DifferentialUniformity`), together with
  `Papers.arxiv_2604_13967.IsPN` and `Papers.arxiv_2604_13967.not_isPN_of_charTwo`.
- `Papers.arxiv_2604_13967.powerFun`, `Papers.arxiv_2604_13967.diffTableCount_power_eq`,
  `Papers.arxiv_2604_13967.differentialUniformity_power_eq_sup`: the power function
  $x \mapsto x^d$ and its DDT scaling law $\delta_F(a, b) = \delta_F(1, b / a^d)$.
- `Papers.arxiv_2604_13967.spectrumOmega`, `Papers.arxiv_2604_13967.diffSpectrum`,
  `Papers.arxiv_2604_13967.diffSpectrum_eq_filter_subset`:
  multiplicity $\omega_i = |\{b \in K : \delta_F(1, b) = i\}|$ and differential spectrum multiset
  $DS_F$ (Definition 1).
- `Papers.arxiv_2604_13967.sum_spectrumOmega`,
  `Papers.arxiv_2604_13967.sum_mul_spectrumOmega`: the fundamental identities
  $\sum_{i=0}^{\Delta_F} \omega_i = |K|$ and $\sum_{i=0}^{\Delta_F} i \omega_i = |K|$ (Eq. (1)).
- `Papers.arxiv_2604_13967.systemN4`,
  `Papers.arxiv_2604_13967.sum_sq_mul_spectrumOmega_mul_sub_one`,
  `Papers.arxiv_2604_13967.sum_sq_mul_spectrumOmega`: the four-variable system solution count
  $N_4$ and second-moment identity $\sum_{i=0}^{\Delta_F} i^2 \omega_i = (N_4 - |K|^2)/(|K| - 1)$
  (Lemma 1, Eqs. (2)–(3)).
- `Papers.arxiv_2604_13967.gf2Finset`, `Papers.arxiv_2604_13967.IsLocallyAPN`,
  `Papers.arxiv_2604_13967.IsLocallyDiff4Uniform`: the prime-subfield finset
  $\mathbb{F}_2 = \{0, 1\}$ and locally APN / locally differentially $4$-uniform predicates
  (Definition 2).
- `Papers.arxiv_2604_13967.fqFinset`, `Papers.arxiv_2604_13967.fqUnitsFinset`,
  `Papers.arxiv_2604_13967.unitCircleFinset`: the subfield $\mathbb{F}_q$, its multiplicative
  group $\mathbb{F}_q^*$, and the unit circle $U_{q+1} = \{x \in \mathbb{F}_{q^2} : x^{q+1} = 1\}$,
  with exact cardinalities $q$, $q - 1$, and $q + 1$.
- `Papers.arxiv_2604_13967.pow_four_eq_self_of_pow_q_eq_sq`,
  `Papers.arxiv_2604_13967.pow_q_eq_sq_iff_of_even`,
  `Papers.arxiv_2604_13967.pow_q_eq_sq_iff_of_odd`: the Frobenius-square identity
  $u^q = u^2 \implies u^4 = u$ over $\mathbb{F}_{q^2}$ and its parity characterizations.
- `Papers.arxiv_2604_13967.nihoExponent`, `Papers.arxiv_2604_13967.nihoPowerFun`:
  the Niho exponent $d = 3q - 2$ and power function $F(x) = x^{3q - 2}$.

## Source correspondence

- `locally4.tex`, Section 1 (lines 160–214): DDT entries
  $\delta_F(a, b)$, differential uniformity $\Delta_F$, PN/APN functions, power-function scaling
  law, Definition 1, Eq. (1), Lemma 1 (`\label{i2omega}`,
  Eqs. `\label{equsystem}` and `\label{i^2omega}`), and Definition 2 (locally APN and locally
  differentially $4$-uniform functions).
- `locally4.tex`, Section 2.1 (line 280) and Section 3 (line 501):
  $\mathbb{F}_{q^2}$ setup with $q = 2^m$, $U_{q+1}$, Frobenius-square root analysis, and the Niho
  power function $F(x) = x^{3q - 2}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open scoped Polynomial

/-! ### Section 1: Difference distribution table and differential uniformity -/

section DDT

/-- A function $F \colon G \to H$ is perfect nonlinear (PN) if it is differentially $1$-uniform
(Section 1, line 164). -/
def IsPN {G H : Type*} [Add G] [Zero G] [Sub H] (F : G → H) : Prop :=
  Function.IsDiffUniform 1 F

lemma isPN_def {G H : Type*} [Add G] [Zero G] [Sub H] (F : G → H) :
    IsPN F = Function.IsDiffUniform 1 F := by
  rfl

@[simp]
lemma isPN_iff {G H : Type*} [Add G] [Zero G] [Sub H] {F : G → H} :
    IsPN F ↔ Function.IsDiffUniform 1 F := by
  rfl

/-- Over a finite field of characteristic $2$, no function is perfect nonlinear (PN), because
$\Delta_F \ge 2$ (Section 1, line 164). -/
theorem not_isPN_of_charTwo {K : Type*} [Field K] [Finite K] [CharP K 2] (F : K → K) :
    ¬ IsPN F := by
  intro h
  rw [isPN_iff, Function.isDiffUniform_iff] at h
  have h2 : 2 ≤ Function.differentialUniformity F :=
    Function.two_le_differentialUniformity CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero F
  omega

/-- In characteristic $2$, the DDT entry $\delta_F(a, b)$ counts solutions to
$F(x + a) + F(x) = b$. -/
lemma diffTableCount_eq_card_add {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (F : K → K) (a b : K) :
    Function.diffTableCount F a b = (Finset.univ.filter fun x : K ↦ F (x + a) + F x = b).card := by
  rw [Function.diffTableCount_eq_card_filter]
  simp only [Function.addDeriv_eq_add_charTwo]

/-- For any fixed input difference $a \in K$, the DDT entries $\delta_F(a, b)$ sum over $b \in K$
to $|K|$. -/
lemma sum_diffTableCount {K : Type*} [Field K] [Fintype K] (F : K → K) (a : K) :
    ∑ b : K, Function.diffTableCount F a b = Fintype.card K := by
  classical
  simp_rw [Function.diffTableCount_eq_card_filter, Function.addDeriv_apply]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun x : K ↦ F (x + a) - F x)
    (s := Finset.univ) (t := Finset.univ)
    (fun x _ ↦ Finset.mem_univ _)).symm

lemma diffTableCount_one_le_differentialUniformity {K : Type*} [Field K] [Finite K]
    (F : K → K) (b : K) :
    Function.diffTableCount F 1 b ≤ Function.differentialUniformity F :=
  Function.le_differentialUniformity F one_ne_zero b

/-- The differential uniformity $\Delta_F$ is bounded by $n$ if and only if $\delta_F(a, b) \le n$
for all $a \ne 0$ and $b \in K$. -/
lemma differentialUniformity_le_iff {K : Type*} [Field K] [Finite K] {F : K → K} {n : ℕ} :
    Function.differentialUniformity F ≤ n ↔
      ∀ a : K, a ≠ 0 → ∀ b : K, Function.diffTableCount F a b ≤ n :=
  ⟨fun h _ ha b ↦ (Function.le_differentialUniformity F ha b).trans h,
    Function.differentialUniformity_le⟩

end DDT

/-! ### Power functions and DDT scaling -/

section PowerFunction

/-- The power function $x \mapsto x^d$ on a carrier $K$ with natural-number powers. -/
def powerFun (K : Type*) [Pow K ℕ] (d : ℕ) (x : K) : K :=
  x ^ d

lemma powerFun_def (K : Type*) [Pow K ℕ] (d : ℕ) :
    powerFun K d = fun x : K ↦ x ^ d := by
  rfl

@[simp]
lemma powerFun_apply {K : Type*} [Pow K ℕ] (d : ℕ) (x : K) :
    powerFun K d x = x ^ d := by
  rfl

/-- For a power function $F(x) = x^d$ over a field $K$, the DDT entries satisfy the scaling
relation $\delta_F(a, b) = \delta_F(1, b / a^d)$ for every $a \in K^*$ and $b \in K$. -/
theorem diffTableCount_power_eq {K : Type*} [Field K] (d : ℕ) {a : K} (ha : a ≠ 0) (b : K) :
    Function.diffTableCount (fun x : K ↦ x ^ d) a b =
      Function.diffTableCount (fun x : K ↦ x ^ d) 1 (b / a ^ d) := by
  rw [Function.diffTableCount_def, Function.diffTableCount_def]
  refine Nat.card_congr
    ⟨fun x ↦ ⟨x.1 / a, ?_⟩, fun y ↦ ⟨a * y.1, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h1 : a ^ d * ((x.1 / a + 1) ^ d - (x.1 / a) ^ d) = (x.1 + a) ^ d - x.1 ^ d := by
      rw [mul_sub, ← mul_pow, ← mul_pow]
      have hadd : a * (x.1 / a + 1) = x.1 + a := by
        rw [mul_add, mul_one, mul_div_cancel₀ x.1 ha]
      rw [hadd, mul_div_cancel₀ x.1 ha]
    have hx : (x.1 + a) ^ d - x.1 ^ d = b := x.2
    rw [Function.addDeriv_apply, eq_div_iff (pow_ne_zero d ha), mul_comm, h1, hx]
  · have h1 : (a * y.1 + a) ^ d - (a * y.1) ^ d = a ^ d * ((y.1 + 1) ^ d - y.1 ^ d) := by
      have hadd : a * y.1 + a = a * (y.1 + 1) := by ring
      rw [hadd, mul_pow, mul_pow, ← mul_sub]
    have hy : (y.1 + 1) ^ d - y.1 ^ d = b / a ^ d := y.2
    rw [Function.addDeriv_apply, h1, hy, mul_div_cancel₀ b (pow_ne_zero d ha)]
  · exact Subtype.ext (mul_div_cancel₀ x.1 ha)
  · exact Subtype.ext (mul_div_cancel_left₀ y.1 ha)

/-- The differential uniformity of a power function $F(x) = x^d$ is the maximum of
$\delta_F(1, b)$ over $b \in K$. -/
theorem differentialUniformity_power_eq_sup {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Function.differentialUniformity (fun x : K ↦ x ^ d) =
      Finset.univ.sup fun b : K ↦ Function.diffTableCount (fun x : K ↦ x ^ d) 1 b := by
  refine le_antisymm ?_ ?_
  · rw [differentialUniformity_le_iff]
    intro a ha b
    rw [diffTableCount_power_eq d ha b]
    exact Finset.le_sup
      (f := fun c : K ↦ Function.diffTableCount (fun x : K ↦ x ^ d) 1 c) (Finset.mem_univ _)
  · refine Finset.sup_le fun b _ ↦ ?_
    exact Function.le_differentialUniformity (fun x : K ↦ x ^ d) one_ne_zero b

end PowerFunction

/-! ### Differential spectrum and moment identities (Definition 1, Eq. (1), and Lemma 1) -/

section DifferentialSpectrum

/-- Multiplicity $\omega_i = |\{b \in K : \delta_F(1, b) = i\}|$ in the differential spectrum
(Definition 1). -/
noncomputable def spectrumOmega {K : Type*} [Field K] (F : K → K) (i : ℕ) : ℕ :=
  Nat.card {b : K // Function.diffTableCount F 1 b = i}

lemma spectrumOmega_def {K : Type*} [Field K] (F : K → K) (i : ℕ) :
    spectrumOmega F i = Nat.card {b : K // Function.diffTableCount F 1 b = i} := by
  rfl

lemma spectrumOmega_eq_card_filter {K : Type*} [Field K] [Fintype K]
    (F : K → K) (i : ℕ) :
    spectrumOmega F i =
      (Finset.univ.filter fun b : K ↦ Function.diffTableCount F 1 b = i).card := by
  rw [spectrumOmega_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The differential spectrum $DS_F = \{\omega_i > 0 : 0 \le i \le \Delta_F\}$ as a multiset of
positive multiplicities (Definition 1). -/
noncomputable def diffSpectrum {K : Type*} [Field K] (F : K → K) : Multiset ℕ :=
  ((Finset.Iic (Function.differentialUniformity F)).val.map (spectrumOmega F)).filter (0 < ·)

lemma diffSpectrum_def {K : Type*} [Field K] (F : K → K) :
    diffSpectrum F =
      ((Finset.Iic (Function.differentialUniformity F)).val.map (spectrumOmega F)).filter
        (0 < ·) := by
  rfl

/-- If `spectrumOmega F i = 0` outside a finset `S ⊆ Iic (Function.differentialUniformity F)`,
then `diffSpectrum F` equals `(S.val.map (spectrumOmega F)).filter (0 < ·)`. -/
lemma diffSpectrum_eq_filter_subset {K : Type*} [Field K] {F : K → K} {S : Finset ℕ}
    (hS : S ⊆ Finset.Iic (Function.differentialUniformity F))
    (hzero : ∀ i ∈ Finset.Iic (Function.differentialUniformity F), i ∉ S →
      spectrumOmega F i = 0) :
    diffSpectrum F = (S.val.map (spectrumOmega F)).filter (0 < ·) := by
  classical
  have hdisj : Disjoint S (Finset.Iic (Function.differentialUniformity F) \ S) :=
    Finset.disjoint_sdiff
  have hval : (Finset.Iic (Function.differentialUniformity F)).val =
      S.val + (Finset.Iic (Function.differentialUniformity F) \ S).val := by
    rw [← Finset.disjUnion_val (s := S) (t := _) hdisj, Finset.disjUnion_eq_union,
      Finset.union_sdiff_of_subset hS]
  have hempty :
      (((Finset.Iic (Function.differentialUniformity F) \ S).val.map (spectrumOmega F)).filter
        (0 < ·)) = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun y hy ↦ ?_
    rw [Multiset.mem_filter] at hy
    rcases Multiset.mem_map.mp hy.1 with ⟨i, hi, rfl⟩
    rw [Finset.mem_val, Finset.mem_sdiff] at hi
    rw [hzero i hi.1 hi.2] at hy
    omega
  rw [diffSpectrum_def, hval, Multiset.map_add, Multiset.filter_add, hempty, add_zero]

lemma spectrumOmega_eq_zero_of_gt {K : Type*} [Field K] [Finite K] {F : K → K} {i : ℕ}
    (hi : Function.differentialUniformity F < i) :
    spectrumOmega F i = 0 := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [spectrumOmega_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _
  exact ne_of_lt (lt_of_le_of_lt (diffTableCount_one_le_differentialUniformity F b) hi)

/-- Weighted fiberwise sum identity
$\sum_{i=0}^{\Delta_F} h(i) \omega_i = \sum_{b \in K} h(\delta_F(1, b))$ for any weight function
$h \colon \mathbb{N} \to \mathbb{N}$. -/
lemma sum_apply_mul_spectrumOmega {K : Type*} [Field K] [Fintype K] (F : K → K) (h : ℕ → ℕ) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity F), h i * spectrumOmega F i =
      ∑ b : K, h (Function.diffTableCount F 1 b) := by
  have hmaps : ∀ b ∈ (Finset.univ : Finset K),
      Function.diffTableCount F 1 b ∈ Finset.Iic (Function.differentialUniformity F) :=
    fun b _ ↦ Finset.mem_Iic.mpr (diffTableCount_one_le_differentialUniformity F b)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst :
      ∑ b ∈ Finset.univ.filter (fun b : K ↦ Function.diffTableCount F 1 b = i),
        h (Function.diffTableCount F 1 b) =
      ∑ b ∈ Finset.univ.filter (fun b : K ↦ Function.diffTableCount F 1 b = i), h i := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(Finset.mem_filter.mp hb).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, spectrumOmega_eq_card_filter]

/-- For any function $F \colon K \to K$, the differential spectrum multiplicities satisfy
$\sum_{i=0}^{\Delta_F} \omega_i = |K|$. -/
lemma sum_spectrumOmega_fn {K : Type*} [Field K] [Fintype K] (F : K → K) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity F), spectrumOmega F i = Fintype.card K := by
  simpa using sum_apply_mul_spectrumOmega F (fun _ ↦ 1)

/-- First fundamental identity in Eq. (1): for a power function
$F(x) = x^d$, $\sum_{i=0}^{\Delta_F} \omega_i = |K|$. -/
theorem sum_spectrumOmega {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
      spectrumOmega (fun x : K ↦ x ^ d) i = Fintype.card K :=
  sum_spectrumOmega_fn (fun x : K ↦ x ^ d)

/-- For any function $F \colon K \to K$, the differential spectrum multiplicities satisfy
$\sum_{i=0}^{\Delta_F} i \omega_i = |K|$. -/
lemma sum_mul_spectrumOmega_fn {K : Type*} [Field K] [Fintype K] (F : K → K) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity F), i * spectrumOmega F i =
      Fintype.card K := by
  rw [← sum_diffTableCount F 1]
  exact sum_apply_mul_spectrumOmega F (fun i ↦ i)

/-- Second fundamental identity in Eq. (1): for a power function
$F(x) = x^d$, $\sum_{i=0}^{\Delta_F} i \omega_i = |K|$. -/
theorem sum_mul_spectrumOmega {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
      i * spectrumOmega (fun x : K ↦ x ^ d) i = Fintype.card K :=
  sum_mul_spectrumOmega_fn (fun x : K ↦ x ^ d)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

variable (K) in
/-- The number of solutions $N_4$ in $K^4$ to the system of equations
$x_1 - x_2 + x_3 - x_4 = 0$ and $x_1^d - x_2^d + x_3^d - x_4^d = 0$ (Lemma 1, Eq. (2)). -/
def systemN4 (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : K × K × K × K ↦
    x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
      x.1 ^ d - x.2.1 ^ d + x.2.2.1 ^ d - x.2.2.2 ^ d = 0).card

variable (K) in
lemma systemN4_def (d : ℕ) :
    systemN4 K d =
      (Finset.univ.filter fun x : K × K × K × K ↦
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
          x.1 ^ d - x.2.1 ^ d + x.2.2.1 ^ d - x.2.2.2 ^ d = 0).card := by
  rfl

/-- In characteristic $2$, $N_4$ counts solutions $(x_1, x_2, x_3, x_4) \in K^4$ to
$x_1 + x_2 + x_3 + x_4 = 0$ and $x_1^d + x_2^d + x_3^d + x_4^d = 0$. -/
lemma systemN4_eq_card_add [CharP K 2] (d : ℕ) :
    systemN4 K d =
      (Finset.univ.filter fun x : K × K × K × K ↦
        x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧
          x.1 ^ d + x.2.1 ^ d + x.2.2.1 ^ d + x.2.2.2 ^ d = 0).card := by
  simp only [systemN4, CharTwo.sub_eq_add]

private lemma sum_diffTableCount_sq (F : K → K) (a : K) :
    ∑ b : K, Function.diffTableCount F a b ^ 2 =
      (Finset.univ.filter fun p : K × K ↦ F (p.1 + a) - F p.1 = F (p.2 + a) - F p.2).card := by
  have hmaps :
      ∀ p ∈ Finset.univ.filter (fun p : K × K ↦ F (p.1 + a) - F p.1 = F (p.2 + a) - F p.2),
        F (p.1 + a) - F p.1 ∈ (Finset.univ : Finset K) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sq, Function.diffTableCount_eq_card_filter, ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Function.addDeriv_apply]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.trans hy.symm, hx⟩, fun ⟨hxy, hx⟩ ↦ ⟨hx, hxy.symm.trans hx⟩⟩

omit [DecidableEq K] in
private lemma sum_diffTableCount_power_sq_of_ne_zero (d : ℕ) {a : K} (ha : a ≠ 0) :
    ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) a b ^ 2 =
      ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b ^ 2 := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  refine Finset.sum_bij (fun b _ ↦ b / a ^ d) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro b₁ _ b₂ _ h
    calc b₁ = b₁ / a ^ d * a ^ d := (div_mul_cancel₀ b₁ had).symm
      _ = b₂ / a ^ d * a ^ d := by rw [h]
      _ = b₂ := div_mul_cancel₀ b₂ had
  · intro c _
    exact ⟨c * a ^ d, Finset.mem_univ _, mul_div_cancel_right₀ c had⟩
  · intro b _
    rw [diffTableCount_power_eq d ha b]

private lemma sum_all_diffTableCount_power_sq_eq_systemN4 (d : ℕ) :
    ∑ a : K, ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) a b ^ 2 = systemN4 K d := by
  simp_rw [sum_diffTableCount_sq]
  have hsum :
      (∑ a : K, (Finset.univ.filter fun p : K × K ↦
        (p.1 + a) ^ d - p.1 ^ d = (p.2 + a) ^ d - p.2 ^ d).card) =
      (Finset.univ.filter fun t : K × K × K ↦
        (t.2.1 + t.1) ^ d - t.2.1 ^ d = (t.2.2 + t.1) ^ d - t.2.2 ^ d).card := by
    have hmaps :
        ∀ t ∈ Finset.univ.filter (fun t : K × K × K ↦
          (t.2.1 + t.1) ^ d - t.2.1 ^ d = (t.2.2 + t.1) ^ d - t.2.2 ^ d),
          t.1 ∈ (Finset.univ : Finset K) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ (a, p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
    · intro p₁ _ p₂ _ h
      cases p₁
      cases p₂
      simpa using h
    · intro t ht
      rcases t with ⟨a', x, y⟩
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      rcases ht with ⟨⟨_, hxy⟩, rfl⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
  rw [hsum, systemN4]
  refine Finset.card_bij (fun t _ ↦ (t.2.1 + t.1, t.2.1, t.2.2, t.2.2 + t.1)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, by ring, ?_⟩
    linear_combination ht.2
  · intro ⟨a₁, x₁, y₁⟩ _ ⟨a₂, x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, rfl, rfl, _⟩
    have ha : a₁ = a₂ := add_left_cancel h1
    subst ha
    rfl
  · intro ⟨x₁, x₂, x₃, x₄⟩ hx
    rw [Finset.mem_filter] at hx
    refine ⟨(x₁ - x₂, x₂, x₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hx4 : x₃ + (x₁ - x₂) = x₄ := by linear_combination hx.2.1
      rw [add_sub_cancel, hx4]
      linear_combination hx.2.2
    · simp only [Prod.mk.injEq, add_sub_cancel, true_and]
      linear_combination hx.2.1

/-- Exact identity relating $\sum_{i=0}^{\Delta_F} i^2 \omega_i$, $|K|$, and $N_4$ before
subtraction: $|K|^2 + (\sum_{i=0}^{\Delta_F} i^2 \omega_i) (|K| - 1) = N_4$. -/
theorem card_sq_add_sum_sq_mul_spectrumOmega_mul_sub_one (d : ℕ) :
    Fintype.card K ^ 2 +
      (∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
        i ^ 2 * spectrumOmega (fun x : K ↦ x ^ d) i) * (Fintype.card K - 1) =
      systemN4 K d := by
  rw [sum_apply_mul_spectrumOmega (fun x : K ↦ x ^ d) (fun i ↦ i ^ 2)]
  rw [← sum_all_diffTableCount_power_sq_eq_systemN4 d]
  rw [← Finset.add_sum_erase Finset.univ
    (fun a : K ↦ ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) a b ^ 2)
    (Finset.mem_univ (0 : K))]
  congr 1
  · rw [sum_diffTableCount_sq]
    have h0 :
        (Finset.univ.filter fun p : K × K ↦
          (p.1 + 0) ^ d - p.1 ^ d = (p.2 + 0) ^ d - p.2 ^ d) = Finset.univ := by
      ext p
      simp
    rw [h0, Finset.card_univ, Fintype.card_prod, sq]
  · have hconst :
        ∑ x ∈ Finset.univ.erase (0 : K),
          ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) x b ^ 2 =
        ∑ _x ∈ Finset.univ.erase (0 : K),
          ∑ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b ^ 2 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact sum_diffTableCount_power_sq_of_ne_zero d (Finset.mem_erase.mp ha).1
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul, mul_comm]

lemma card_sq_le_systemN4 (d : ℕ) : Fintype.card K ^ 2 ≤ systemN4 K d := by
  rw [← card_sq_add_sum_sq_mul_spectrumOmega_mul_sub_one d]
  exact Nat.le_add_right _ _

/-- Multiplication-cleared form of Lemma 1 (`\label{i2omega}`, Eq. (3)):
$(\sum_{i=0}^{\Delta_F} i^2 \omega_i) (|K| - 1) = N_4 - |K|^2$. -/
theorem sum_sq_mul_spectrumOmega_mul_sub_one (d : ℕ) :
    (∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
      i ^ 2 * spectrumOmega (fun x : K ↦ x ^ d) i) * (Fintype.card K - 1) =
      systemN4 K d - Fintype.card K ^ 2 := by
  rw [← card_sq_add_sum_sq_mul_spectrumOmega_mul_sub_one d, Nat.add_sub_cancel_left]

/-- Lemma 1 (`\label{i2omega}`, Eq. `\label{i^2omega}`) in $\mathbb{N}$:
$\sum_{i=0}^{\Delta_F} i^2 \omega_i = (N_4 - |K|^2) / (|K| - 1)$. -/
theorem sum_sq_mul_spectrumOmega (d : ℕ) :
    ∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
      i ^ 2 * spectrumOmega (fun x : K ↦ x ^ d) i =
      (systemN4 K d - Fintype.card K ^ 2) / (Fintype.card K - 1) := by
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hpos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt hcard
  rw [← sum_sq_mul_spectrumOmega_mul_sub_one d, Nat.mul_div_cancel _ hpos]

/-- Lemma 1 (`\label{i2omega}`, Eq. `\label{i^2omega}`) over $\mathbb{Q}$:
$\sum_{i=0}^{\Delta_F} i^2 \omega_i = (N_4 - |K|^2) / (|K| - 1)$. -/
theorem sum_sq_mul_spectrumOmega_rat (d : ℕ) :
    (∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
      (i : ℚ) ^ 2 * (spectrumOmega (fun x : K ↦ x ^ d) i : ℚ)) =
      ((systemN4 K d : ℚ) - (Fintype.card K : ℚ) ^ 2) / ((Fintype.card K : ℚ) - 1) := by
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hne : ((Fintype.card K : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (Fintype.card K : ℚ) := by exact_mod_cast hcard
    linarith
  rw [eq_div_iff hne]
  have hid := card_sq_add_sum_sq_mul_spectrumOmega_mul_sub_one (K := K) d
  have hid_rat :
      (Fintype.card K : ℚ) ^ 2 +
        (∑ i ∈ Finset.Iic (Function.differentialUniformity (fun x : K ↦ x ^ d)),
          (i : ℚ) ^ 2 * (spectrumOmega (fun x : K ↦ x ^ d) i : ℚ)) *
          ((Fintype.card K : ℚ) - 1) =
        (systemN4 K d : ℚ) := by
    have h1 : (1 : ℕ) ≤ Fintype.card K := le_of_lt hcard
    have := congrArg (Nat.cast (R := ℚ)) hid
    push_cast [Nat.cast_sub h1] at this
    exact this
  linarith

end DifferentialSpectrum

/-! ### Locally APN and locally differentially $4$-uniform functions (Definition 2) -/

section LocallyUniform

variable {K : Type*} [Field K]

/-- A function $F \colon K \to K$ is locally APN if $\delta_F(1, b) \le 2$ for all
$b \in K \setminus \{0, 1\}$ (Definition 2). -/
def IsLocallyAPN (F : K → K) : Prop :=
  ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2

lemma isLocallyAPN_def (F : K → K) :
    IsLocallyAPN F = (∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2) := by
  rfl

@[simp]
lemma isLocallyAPN_iff {F : K → K} :
    IsLocallyAPN F ↔ ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2 := by
  rfl

/-- A function $F \colon K \to K$ is locally differentially $4$-uniform if $\delta_F(1, b) \le 4$
for all $b \in K \setminus \{0, 1\}$ (Definition 2). -/
def IsLocallyDiff4Uniform (F : K → K) : Prop :=
  ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 4

lemma isLocallyDiff4Uniform_def (F : K → K) :
    IsLocallyDiff4Uniform F = (∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 4) := by
  rfl

@[simp]
lemma isLocallyDiff4Uniform_iff {F : K → K} :
    IsLocallyDiff4Uniform F ↔ ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 4 := by
  rfl

lemma IsLocallyAPN.isLocallyDiff4Uniform {F : K → K} (h : IsLocallyAPN F) :
    IsLocallyDiff4Uniform F :=
  fun b hb0 hb1 ↦ le_trans (h b hb0 hb1) (by decide)

variable [DecidableEq K]

variable (K) in
/-- The prime-subfield finset $\mathbb{F}_2 = \{0, 1\} \subseteq K$. -/
def gf2Finset : Finset K :=
  {0, 1}

variable (K) in
lemma gf2Finset_def :
    gf2Finset K = ({0, 1} : Finset K) := by
  rfl

@[simp]
lemma mem_gf2Finset_iff {x : K} : x ∈ gf2Finset K ↔ x = 0 ∨ x = 1 := by
  simp [gf2Finset]

/-- Over any field, $x \in \{0, 1\}$ if and only if $x^2 = x$. -/
lemma mem_gf2Finset_iff_sq_eq {x : K} : x ∈ gf2Finset K ↔ x ^ 2 = x := by
  rw [mem_gf2Finset_iff]
  constructor
  · rintro (rfl | rfl) <;> ring
  · intro h
    have hmul : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with hx | hx
    · exact Or.inl hx
    · exact Or.inr (sub_eq_zero.mp hx)

@[simp]
lemma card_gf2Finset : (gf2Finset K).card = 2 := by
  rw [gf2Finset, Finset.card_pair zero_ne_one]

lemma isLocallyAPN_iff_notMem_gf2Finset {F : K → K} :
    IsLocallyAPN F ↔ ∀ b : K, b ∉ gf2Finset K → Function.diffTableCount F 1 b ≤ 2 := by
  simp only [isLocallyAPN_iff, mem_gf2Finset_iff, not_or, and_imp]

lemma isLocallyDiff4Uniform_iff_notMem_gf2Finset {F : K → K} :
    IsLocallyDiff4Uniform F ↔ ∀ b : K, b ∉ gf2Finset K → Function.diffTableCount F 1 b ≤ 4 := by
  simp only [isLocallyDiff4Uniform_iff, mem_gf2Finset_iff, not_or, and_imp]

end LocallyUniform

/-! ### Quadratic extension $\mathbb{F}_{q^2}$, $U_{q+1}$, and Frobenius-square lemma -/

section QuadraticExtension

variable {F : Type*} [Field F] [Fintype F] {q m : ℕ}

/-- Any finite field $F$ of cardinality $q^2$ with $q = 2^m$ ($m \ge 1$) has characteristic $2$. -/
theorem charP_two_of_card_eq (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    CharP F 2 := by
  have hcast : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
  have h2m_pos : 0 < 2 * m := by omega
  have hpow : ((2 : ℕ) : F) ^ (2 * m) = 0 := by
    have hcard_eq : Fintype.card F = 2 ^ (2 * m) := by
      rw [hcard, hq, ← pow_mul, mul_comm]
    rw [hcard_eq] at hcast
    simpa using hcast
  have h2 : ((2 : ℕ) : F) = 0 := by
    by_contra hne
    exact pow_ne_zero (2 * m) hne hpow
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp h2
  have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have heq : ringChar F = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact False.elim (hprime.ne_one h1)
    · exact h2'
  exact ringChar.of_eq heq

/-- If $|F| = q^2$, then $q \ge 2$. -/
lemma two_le_of_card_eq_sq (hcard : Fintype.card F = q ^ 2) : 2 ≤ q := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hcard] at h1
  by_contra hlt
  push Not at hlt
  interval_cases q <;> norm_num at h1

/-- In a finite field $F$ with $|F| = q^2$, every element satisfies $x^{q^2} = x$. -/
theorem pow_card_eq_self (hcard : Fintype.card F = q ^ 2) (x : F) :
    x ^ (q ^ 2) = x := by
  rw [← hcard]
  exact FiniteField.pow_card x

/-- In a finite field $F$ with $|F| = q^2$, every nonzero element satisfies $x^{q^2 - 1} = 1$. -/
theorem pow_card_sub_one_eq_one (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ≠ 0) :
    x ^ (q ^ 2 - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

/-- **Frobenius-square lemma**: in a finite field $F$ of cardinality $q^2$, any element $u \in F$
satisfying $u^q = u^2$ satisfies $u^4 = u$. -/
theorem pow_four_eq_self_of_pow_q_eq_sq (hcard : Fintype.card F = q ^ 2) {u : F}
    (hu : u ^ q = u ^ 2) : u ^ 4 = u := by
  calc u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = (u ^ q) ^ 2 := by rw [← hu]
    _ = (u ^ 2) ^ q := by ring
    _ = (u ^ q) ^ q := by rw [← hu]
    _ = u ^ (q ^ 2) := by ring
    _ = u := pow_card_eq_self hcard u

/-- For every even natural number $m$, $3 \mid 2^m - 1$. -/
lemma three_dvd_pow_two_sub_one_of_even {m : ℕ} (heven : Even m) :
    3 ∣ 2 ^ m - 1 := by
  rcases heven with ⟨k, rfl⟩
  rw [← two_mul, pow_mul]
  change 3 ∣ 4 ^ k - 1
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      rw [pow_succ']
      omega
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

/-- For every odd natural number $m$, $3 \mid 2^m - 2$. -/
lemma three_dvd_pow_two_sub_two_of_odd {m : ℕ} (hodd : Odd m) :
    3 ∣ 2 ^ m - 2 := by
  rcases hodd with ⟨k, rfl⟩
  have hstep : 2 ^ (2 * k + 1) - 2 = 2 * (2 ^ (2 * k) - 1) := by
    have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by decide)
    rw [pow_succ']
    omega
  rw [hstep]
  exact dvd_mul_of_dvd_right (three_dvd_pow_two_sub_one_of_even ⟨k, by ring⟩) 2

/-- When $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$, the equation $u^q = u^2$ in $F$ has only
the solutions $u = 0$ and $u = 1$. -/
theorem pow_q_eq_sq_iff_of_even (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {u : F} :
    u ^ q = u ^ 2 ↔ u = 0 ∨ u = 1 := by
  have hq_pos : 1 ≤ q := by
    rw [hq]
    exact Nat.one_le_pow m 2 (by decide)
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  constructor
  · intro hu
    have hu4 : u ^ 4 = u := pow_four_eq_self_of_pow_q_eq_sq hcard hu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      have hu3 : u ^ 3 = 1 := by
        apply mul_right_cancel₀ hu0
        calc u ^ 3 * u = u ^ 4 := by ring
          _ = u := hu4
          _ = 1 * u := (one_mul u).symm
      have hdvd : 3 ∣ q - 1 := by
        rw [hq]
        exact three_dvd_pow_two_sub_one_of_even heven
      rcases hdvd with ⟨k, hk⟩
      have huq1 : u ^ (q - 1) = 1 := by
        rw [hk, pow_mul, hu3, one_pow]
      have huq : u ^ q = u := by
        calc u ^ q = u ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
          _ = u ^ (q - 1) * u := pow_succ u (q - 1)
          _ = 1 * u := by rw [huq1]
          _ = u := one_mul u
      have hu2 : u ^ 2 = u := hu.symm.trans huq
      apply mul_right_cancel₀ hu0
      calc u * u = u ^ 2 := by ring
        _ = u := hu2
        _ = 1 * u := (one_mul u).symm
  · rintro (rfl | rfl)
    · rw [zero_pow (by omega), zero_pow (by decide)]
    · simp

/-- When $q = 2^m$ with $m \ge 1$ odd and $|F| = q^2$, $u^q = u^2$ if and only if $u^4 = u$. -/
theorem pow_q_eq_sq_iff_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) {u : F} :
    u ^ q = u ^ 2 ↔ u ^ 4 = u := by
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  constructor
  · exact pow_four_eq_self_of_pow_q_eq_sq hcard
  · intro hu4
    by_cases hu0 : u = 0
    · subst hu0
      rw [zero_pow (by omega), zero_pow (by decide)]
    · have hu3 : u ^ 3 = 1 := by
        apply mul_right_cancel₀ hu0
        calc u ^ 3 * u = u ^ 4 := by ring
          _ = u := hu4
          _ = 1 * u := (one_mul u).symm
      have hdvd : 3 ∣ q - 2 := by
        rw [hq]
        exact three_dvd_pow_two_sub_two_of_odd hodd
      rcases hdvd with ⟨k, hk⟩
      have hq_eq : q = 3 * k + 2 := by omega
      rw [hq_eq, pow_add, pow_mul, hu3, one_pow, one_mul]

variable [DecidableEq F]

variable (F) in
/-- The subfield finset $\mathbb{F}_q = \{x \in F : x^q = x\}$. -/
def fqFinset (q : ℕ) : Finset F :=
  Finset.univ.filter fun x : F ↦ x ^ q = x

variable (F) in
lemma fqFinset_def (q : ℕ) :
    fqFinset F q = Finset.univ.filter fun x : F ↦ x ^ q = x := by
  rfl

@[simp]
lemma mem_fqFinset_iff {x : F} : x ∈ fqFinset F q ↔ x ^ q = x := by
  simp [fqFinset]

variable (F) in
/-- The multiplicative subgroup finset $\mathbb{F}_q^* = \{x \in F : x^{q - 1} = 1\}$. -/
def fqUnitsFinset (q : ℕ) : Finset F :=
  Finset.univ.filter fun x : F ↦ x ^ (q - 1) = 1

variable (F) in
lemma fqUnitsFinset_def (q : ℕ) :
    fqUnitsFinset F q = Finset.univ.filter fun x : F ↦ x ^ (q - 1) = 1 := by
  rfl

@[simp]
lemma mem_fqUnitsFinset_iff {x : F} : x ∈ fqUnitsFinset F q ↔ x ^ (q - 1) = 1 := by
  simp [fqUnitsFinset]

/-- For $q \ge 2$, $x \in \mathbb{F}_q^*$ if and only if $x \in \mathbb{F}_q$ and $x \ne 0$. -/
theorem mem_fqUnitsFinset_iff_mem_fqFinset_of_two_le (hq : 2 ≤ q) {x : F} :
    x ∈ fqUnitsFinset F q ↔ x ∈ fqFinset F q ∧ x ≠ 0 := by
  rw [mem_fqUnitsFinset_iff, mem_fqFinset_iff]
  have hq1 : q - 1 ≠ 0 := by omega
  have hq_eq : q - 1 + 1 = q := by omega
  constructor
  · intro h
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hq1] at h
      exact zero_ne_one h
    refine ⟨?_, hx0⟩
    calc x ^ q = x ^ (q - 1 + 1) := by rw [hq_eq]
      _ = x ^ (q - 1) * x := pow_succ x (q - 1)
      _ = 1 * x := by rw [h]
      _ = x := one_mul x
  · rintro ⟨hx, hx0⟩
    apply mul_right_cancel₀ hx0
    calc x ^ (q - 1) * x = x ^ (q - 1 + 1) := (pow_succ x (q - 1)).symm
      _ = x ^ q := by rw [hq_eq]
      _ = x := hx
      _ = 1 * x := (one_mul x).symm

/-- When $|F| = q^2$, $x \in \mathbb{F}_q^*$ if and only if $x \in \mathbb{F}_q$ and $x \ne 0$. -/
theorem mem_fqUnitsFinset_iff_mem_fqFinset (hcard : Fintype.card F = q ^ 2) {x : F} :
    x ∈ fqUnitsFinset F q ↔ x ∈ fqFinset F q ∧ x ≠ 0 :=
  mem_fqUnitsFinset_iff_mem_fqFinset_of_two_le (two_le_of_card_eq_sq hcard)

variable (F) in
/-- The unit circle finset $U_{q+1} = \{x \in F : x^{q + 1} = 1\}$ (Section 2.1). -/
def unitCircleFinset (q : ℕ) : Finset F :=
  Finset.univ.filter fun x : F ↦ x ^ (q + 1) = 1

variable (F) in
lemma unitCircleFinset_def (q : ℕ) :
    unitCircleFinset F q = Finset.univ.filter fun x : F ↦ x ^ (q + 1) = 1 := by
  rfl

@[simp]
lemma mem_unitCircleFinset_iff {x : F} : x ∈ unitCircleFinset F q ↔ x ^ (q + 1) = 1 := by
  simp [unitCircleFinset]

lemma ne_zero_of_mem_unitCircleFinset {x : F} (hx : x ∈ unitCircleFinset F q) : x ≠ 0 := by
  rw [mem_unitCircleFinset_iff] at hx
  rintro rfl
  rw [zero_pow (Nat.succ_ne_zero q)] at hx
  exact zero_ne_one hx

lemma pow_q_eq_inv_of_mem_unitCircleFinset {x : F} (hx : x ∈ unitCircleFinset F q) :
    x ^ q = x⁻¹ := by
  rw [mem_unitCircleFinset_iff, pow_succ] at hx
  exact eq_inv_of_mul_eq_one_left hx

private lemma card_filter_pow_eq_le {d : ℕ} (hd : 1 ≤ d) (c : F) :
    (Finset.univ.filter fun x : F ↦ x ^ d = c).card ≤ d := by
  have hne : (Polynomial.X ^ d - Polynomial.C c : F[X]) ≠ 0 := by
    have hdeg : (Polynomial.X ^ d - Polynomial.C c : F[X]).natDegree = d := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub :
      (Finset.univ.filter fun x : F ↦ x ^ d = c) ⊆
        (Polynomial.X ^ d - Polynomial.C c : F[X]).roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      hx.2, sub_self]
  calc (Finset.univ.filter fun x : F ↦ x ^ d = c).card
      ≤ (Polynomial.X ^ d - Polynomial.C c : F[X]).roots.toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ (Polynomial.X ^ d - Polynomial.C c : F[X]).roots.card :=
        Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ d - Polynomial.C c : F[X]).natDegree :=
        Polynomial.card_roots' _
    _ = d := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]

/-- For every positive divisor $d$ of $|F| - 1$, the equation $x^d = 1$ has exactly $d$ solutions
in the finite field $F$. -/
theorem card_filter_pow_eq_one_of_dvd {d : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ Fintype.card F - 1) :
    (Finset.univ.filter fun x : F ↦ x ^ d = 1).card = d := by
  rcases hdvd with ⟨k, hk⟩
  have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt hcard1
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hk
      omega
    · exact hkpos
  let S : Finset F := Finset.univ.erase 0
  let R : Finset F := Finset.univ.filter fun y : F ↦ y ^ d = 1
  have hS_card : S.card = d * k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hk]
  have hmaps : ∀ x ∈ S, x ^ k ∈ R := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, mul_comm, ← hk, FiniteField.pow_card_sub_one_eq_one x hx0]
  have hfib_le : ∀ y ∈ R, (S.filter fun x : F ↦ x ^ k = y).card ≤ k := by
    intro y _
    refine le_trans (Finset.card_le_card ?_) (card_filter_pow_eq_le hkpos y)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  have hsum : d * k = ∑ y ∈ R, (S.filter fun x : F ↦ x ^ k = y).card := by
    rw [← hS_card]
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hR_le : R.card ≤ d := card_filter_pow_eq_le hd 1
  have hR_ge : d * k ≤ R.card * k := by
    calc d * k = ∑ y ∈ R, (S.filter fun x : F ↦ x ^ k = y).card := hsum
      _ ≤ ∑ _y ∈ R, k := Finset.sum_le_sum hfib_le
      _ = R.card * k := by rw [Finset.sum_const, smul_eq_mul]
  exact le_antisymm hR_le (Nat.le_of_mul_le_mul_right hR_ge hkpos)

/-- When $|F| = q^2$, the multiplicative group $\mathbb{F}_q^*$ has cardinality $q - 1$. -/
theorem card_fqUnitsFinset (hcard : Fintype.card F = q ^ 2) :
    (fqUnitsFinset F q).card = q - 1 := by
  have hq : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hdvd : q - 1 ∣ Fintype.card F - 1 := by
    rw [hcard]
    refine ⟨q + 1, ?_⟩
    have h1 := Nat.sq_sub_sq q 1
    simpa [mul_comm] using h1
  exact card_filter_pow_eq_one_of_dvd (by omega) hdvd

/-- When $|F| = q^2$, the subfield $\mathbb{F}_q$ has cardinality $q$. -/
theorem card_fqFinset (hcard : Fintype.card F = q ^ 2) :
    (fqFinset F q).card = q := by
  have hq : 2 ≤ q := two_le_of_card_eq_sq hcard
  have hins : fqFinset F q = insert (0 : F) (fqUnitsFinset F q) := by
    ext x
    rw [Finset.mem_insert, mem_fqUnitsFinset_iff_mem_fqFinset hcard]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx, hx0⟩
    · rintro (rfl | ⟨hx, _⟩)
      · rw [mem_fqFinset_iff, zero_pow (by omega)]
      · exact hx
  have h0 : (0 : F) ∉ fqUnitsFinset F q := by
    rw [mem_fqUnitsFinset_iff_mem_fqFinset hcard]
    rintro ⟨_, hne⟩
    exact hne rfl
  rw [hins, Finset.card_insert_of_notMem h0, card_fqUnitsFinset hcard,
    Nat.sub_add_cancel (by omega)]

/-- When $|F| = q^2$, the unit circle $U_{q+1}$ has cardinality $q + 1$. -/
theorem card_unitCircleFinset (hcard : Fintype.card F = q ^ 2) :
    (unitCircleFinset F q).card = q + 1 := by
  have hdvd : q + 1 ∣ Fintype.card F - 1 := by
    rw [hcard]
    refine ⟨q - 1, ?_⟩
    have h1 := Nat.sq_sub_sq q 1
    simpa using h1
  exact card_filter_pow_eq_one_of_dvd (by omega) hdvd

/-- In any finite field $F$ with $|F| = q^2$ and $q = 2^m$ ($m \ge 1$), the subfield
$\mathbb{F}_4 = \{u \in F : u^4 = u\}$ has cardinality $4$. -/
theorem card_filter_pow_four_eq_self (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) :
    (Finset.univ.filter fun u : F ↦ u ^ 4 = u).card = 4 := by
  have hq2_pos : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hdvd : 3 ∣ Fintype.card F - 1 := by
    have hq2 : q ^ 2 = 2 ^ (2 * m) := by
      rw [hq, ← pow_mul, mul_comm]
    rw [hcard, hq2]
    exact three_dvd_pow_two_sub_one_of_even ⟨m, by ring⟩
  have hcard3 : (Finset.univ.filter fun u : F ↦ u ^ 3 = 1).card = 3 :=
    card_filter_pow_eq_one_of_dvd (by omega) hdvd
  have hins :
      (Finset.univ.filter fun u : F ↦ u ^ 4 = u) =
        insert (0 : F) (Finset.univ.filter fun u : F ↦ u ^ 3 = 1) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hu4
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · right
        apply mul_right_cancel₀ hu0
        calc u ^ 3 * u = u ^ 4 := by ring
          _ = u := hu4
          _ = 1 * u := (one_mul u).symm
    · rintro (rfl | hu3)
      · ring
      · calc u ^ 4 = u ^ 3 * u := by ring
          _ = 1 * u := by rw [hu3]
          _ = u := one_mul u
  have h0 : (0 : F) ∉ Finset.univ.filter fun u : F ↦ u ^ 3 = 1 := by
    rw [Finset.mem_filter]
    rintro ⟨_, h⟩
    norm_num at h
  rw [hins, Finset.card_insert_of_notMem h0, hcard3]

/-- When $q = 2^m$ with $m \ge 1$ odd and $|F| = q^2$, the equation $u^q = u^2$ has exactly $4$
solutions in $F$. -/
theorem card_filter_pow_q_eq_sq_of_odd (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard : Fintype.card F = q ^ 2) :
    (Finset.univ.filter fun u : F ↦ u ^ q = u ^ 2).card = 4 := by
  have hcongr :
      (Finset.univ.filter fun u : F ↦ u ^ q = u ^ 2) =
        (Finset.univ.filter fun u : F ↦ u ^ 4 = u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact pow_q_eq_sq_iff_of_odd hq hm hodd hcard
  rw [hcongr, card_filter_pow_four_eq_self hq hm hcard]

/-- The Niho exponent $d = 3q - 2$ studied in `arXiv:2604.13967v1`. -/
def nihoExponent (q : ℕ) : ℕ :=
  3 * q - 2

lemma nihoExponent_def (q : ℕ) : nihoExponent q = 3 * q - 2 := by
  rfl

/-- The Niho power function $F(x) = x^{3q - 2}$ over a carrier $F$ with natural-number powers. -/
def nihoPowerFun (F : Type*) [Pow F ℕ] (q : ℕ) (x : F) : F :=
  x ^ (3 * q - 2)

lemma nihoPowerFun_def (F : Type*) [Pow F ℕ] (q : ℕ) :
    nihoPowerFun F q = fun x : F ↦ x ^ (3 * q - 2) := by
  rfl

@[simp]
lemma nihoPowerFun_apply {F : Type*} [Pow F ℕ] (q : ℕ) (x : F) :
    nihoPowerFun F q x = x ^ (3 * q - 2) := by
  rfl

lemma nihoPowerFun_eq_powerFun (F : Type*) [Pow F ℕ] (q : ℕ) :
    nihoPowerFun F q = powerFun F (nihoExponent q) := by
  rfl

end QuadraticExtension

end Papers.arxiv_2604_13967
