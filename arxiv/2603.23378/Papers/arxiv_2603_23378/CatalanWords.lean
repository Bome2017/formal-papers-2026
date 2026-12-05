module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.LatticePath.ContinuedFraction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.List.Chain
public import Mathlib.RingTheory.PowerSeries.Catalan

/-!
# Catalan Words, Automaton Dyck Paths, and the Catalan Continued Fraction

Formalizes Section 1 (*Catalan words*, Figures 1–3) of Helmut Prodinger,
*"Letters of a given type in Catalan words: A continued fraction approach"* (`arXiv:2603.23378v2`):

* **Catalan generating series** (`catalanGF`): formal power series `C(z) = ∑_{n ≥ 0} C_n z^n`
  over an arbitrary commutative ring `A`, binomial coefficient formula
  `(n + 1) C_n = (2n).choose n`, first-return functional equation `C(z) = 1 / (1 - z C(z))`,
  quadratic radical closed form `(1 - 2 z C(z))^2 = 1 - 4 z` and `C_{\mathbb{R}}(z) =
  (1 - \sqrt{1 - 4z}) / (2z)`, and iterated S-fraction representation
  `catalanGF A = PowerSeries.sFraction (fun _ ↦ 1)`.
* **Catalan words** (`CatalanWord`): words `a₁ a₂ … aₙ` over `{1, 2, 3, …}` satisfying `a₁ = 1`
  (when `n ≥ 1`) and `aᵢ₊₁ ≤ aᵢ + 1`, equipped with computable `Fintype` enumeration and the
  explicit `n = 3` five-word witness `{111, 112, 121, 122, 123}` from Figure 2.
* **Automaton bijection and forward-step variable weights** (`dyckPathEquivCatalanWord`,
  `CatalanWord.weight`): constructive bijection between length-`2n` automaton Dyck walks
  (`Combinatorics.DyckPath (2 * n) 0 0`) and `CatalanWord n` via forward-step labels `y + 1`,
  height-bound correspondence, and exact preservation of multivariate step weights `v₁, v₂, …`
  from Figure 3.
-/

@[expose] public section

open scoped PowerSeries
open PaperLib

namespace Papers.arxiv_2603_23378

/-! ### The Catalan generating series `C(z)` and its functional, radical, and S-fraction forms -/

/-- The Catalan generating series `C(z) = ∑_{n ≥ 0} catalan n · z^n` in `A⟦X⟧` over an
arbitrary commutative ring `A`. -/
noncomputable def catalanGF (A : Type*) [CommRing A] : A⟦X⟧ :=
  PowerSeries.map (Nat.castRingHom A) PowerSeries.catalanSeries

/-- Coefficient `n` of `catalanGF A` is `(catalan n : A)`. -/
@[simp]
theorem coeff_catalanGF (A : Type*) [CommRing A] (n : ℕ) :
    PowerSeries.coeff n (catalanGF A) = (catalan n : A) := by
  simp [catalanGF]

/-- Constant coefficient of `catalanGF A` is `1`. -/
@[simp]
theorem constantCoeff_catalanGF (A : Type*) [CommRing A] :
    PowerSeries.constantCoeff (catalanGF A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catalanGF, catalan_zero, Nat.cast_one]

/-- `catalanGF A` is a unit in `A⟦X⟧`. -/
theorem isUnit_catalanGF (A : Type*) [CommRing A] : IsUnit (catalanGF A) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_catalanGF]
  exact isUnit_one

/-- Clearing-denominator binomial identity `(n + 1) [z^n] C(z) = \binom{2n}{n}` (Figure 1). -/
theorem succ_mul_coeff_catalanGF (A : Type*) [CommRing A] (n : ℕ) :
    (n + 1 : A) * PowerSeries.coeff n (catalanGF A) = ((2 * n).choose n : A) := by
  have hnat : (n + 1) * catalan n = (2 * n).choose n := succ_mul_catalan_eq_centralBinom n
  rw [coeff_catalanGF]
  calc
    (n + 1 : A) * (catalan n : A) = (((n + 1) * catalan n : ℕ) : A) := by push_cast; ring
    _ = ((2 * n).choose n : A) := by rw [hnat]

/-- Exact rational closed form `[z^n] C(z) = \frac{1}{n + 1} \binom{2n}{n}` (Figure 1, Section 1).
-/
theorem coeff_catalanGF_rat (n : ℕ) :
    PowerSeries.coeff n (catalanGF ℚ) = 1 / (n + 1 : ℚ) * ((2 * n).choose n : ℚ) := by
  have hne : (n + 1 : ℚ) ≠ 0 := by positivity
  have hmul := succ_mul_coeff_catalanGF ℚ n
  calc
    PowerSeries.coeff n (catalanGF ℚ) =
        1 / (n + 1 : ℚ) * ((n + 1 : ℚ) * PowerSeries.coeff n (catalanGF ℚ)) := by
      field_simp
    _ = 1 / (n + 1 : ℚ) * ((2 * n).choose n : ℚ) := by rw [hmul]

/-- Quadratic functional equation `C(z) = 1 + z C(z)^2` in `A⟦X⟧`. -/
theorem catalanGF_eq_one_add_X_mul_sq (A : Type*) [CommRing A] :
    catalanGF A = 1 + PowerSeries.X * catalanGF A ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom A))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  change (catalanGF A) ^ 2 * PowerSeries.X + 1 = catalanGF A at h
  linear_combination -h

/-- First-return decomposition identity `C(z) (1 - z C(z)) = 1` in `A⟦X⟧` (Section 1). -/
theorem catalanGF_mul_one_sub_X_mul (A : Type*) [CommRing A] :
    catalanGF A * (1 - PowerSeries.X * catalanGF A) = 1 := by
  calc
    catalanGF A * (1 - PowerSeries.X * catalanGF A) =
        catalanGF A - PowerSeries.X * catalanGF A ^ 2 := by ring
    _ = (1 + PowerSeries.X * catalanGF A ^ 2) - PowerSeries.X * catalanGF A ^ 2 := by
      nth_rw 1 [catalanGF_eq_one_add_X_mul_sq A]
    _ = 1 := by ring

/-- Reciprocal first-return identity `C(z) = (1 - z C(z))⁻¹` in `A⟦X⟧` (Section 1). -/
theorem catalanGF_eq_inv_one_sub_X_mul (A : Type*) [CommRing A] :
    catalanGF A = Ring.inverse (1 - PowerSeries.X * catalanGF A) := by
  have h := catalanGF_mul_one_sub_X_mul A
  have hu : IsUnit (1 - PowerSeries.X * catalanGF A) :=
    isUnit_iff_exists_inv'.mpr ⟨catalanGF A, h⟩
  calc
    catalanGF A = catalanGF A * ((1 - PowerSeries.X * catalanGF A) *
        Ring.inverse (1 - PowerSeries.X * catalanGF A)) := by
      rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (catalanGF A * (1 - PowerSeries.X * catalanGF A)) *
        Ring.inverse (1 - PowerSeries.X * catalanGF A) := by rw [← mul_assoc]
    _ = Ring.inverse (1 - PowerSeries.X * catalanGF A) := by rw [h, one_mul]

/-- The formal square-root series `√(1 - 4z) = 1 - 2 z C(z)` in `A⟦X⟧`. -/
noncomputable def sqrtOneSubFourX (A : Type*) [CommRing A] : A⟦X⟧ :=
  1 - 2 * PowerSeries.X * catalanGF A

/-- Constant coefficient of `sqrtOneSubFourX A` is `1`. -/
@[simp]
theorem constantCoeff_sqrtOneSubFourX (A : Type*) [CommRing A] :
    PowerSeries.constantCoeff (sqrtOneSubFourX A) = 1 := by
  simp [sqrtOneSubFourX]

/-- Formal radical identity `(1 - 2 z C(z))^2 = 1 - 4 z` in `A⟦X⟧` corresponding to
`C(z) = (1 - √(1 - 4z)) / (2z)` (Section 1). -/
theorem sqrtOneSubFourX_sq (A : Type*) [CommRing A] :
    (sqrtOneSubFourX A) ^ 2 = 1 - 4 * PowerSeries.X := by
  unfold sqrtOneSubFourX
  calc
    (1 - 2 * PowerSeries.X * catalanGF A) ^ 2 =
        1 - 4 * PowerSeries.X * (catalanGF A - PowerSeries.X * catalanGF A ^ 2) := by ring
    _ = 1 - 4 * PowerSeries.X *
        ((1 + PowerSeries.X * catalanGF A ^ 2) - PowerSeries.X * catalanGF A ^ 2) := by
      nth_rw 1 [catalanGF_eq_one_add_X_mul_sq A]
    _ = 1 - 4 * PowerSeries.X := by ring

/-- Solving `sqrtOneSubFourX A = 1 - 2 z C(z)` for `2 z C(z)`. -/
theorem two_mul_X_mul_catalanGF (A : Type*) [CommRing A] :
    2 * PowerSeries.X * catalanGF A = 1 - sqrtOneSubFourX A := by
  unfold sqrtOneSubFourX
  ring

/-- Uniqueness of the formal power series square root of `1 - 4z` with constant term `1` whenever
`2` is a unit in `A` (in particular over `ℚ` and `ℝ`). -/
theorem eq_sqrtOneSubFourX_of_sq {A : Type*} [CommRing A] (h2 : IsUnit (2 : A))
    {S : A⟦X⟧} (hsq : S ^ 2 = 1 - 4 * PowerSeries.X) (hc : PowerSeries.constantCoeff S = 1) :
    S = sqrtOneSubFourX A := by
  have hprod : (S - sqrtOneSubFourX A) * (S + sqrtOneSubFourX A) = 0 := by
    calc
      (S - sqrtOneSubFourX A) * (S + sqrtOneSubFourX A) =
          S ^ 2 - (sqrtOneSubFourX A) ^ 2 := by ring
      _ = 0 := by rw [hsq, sqrtOneSubFourX_sq, sub_self]
  have hunit : IsUnit (S + sqrtOneSubFourX A) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hc, constantCoeff_sqrtOneSubFourX]
    simpa [one_add_one_eq_two] using h2
  have hzero : S - sqrtOneSubFourX A = 0 := by
    calc
      S - sqrtOneSubFourX A =
          (S - sqrtOneSubFourX A) * ((S + sqrtOneSubFourX A) *
            Ring.inverse (S + sqrtOneSubFourX A)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
      _ = ((S - sqrtOneSubFourX A) * (S + sqrtOneSubFourX A)) *
          Ring.inverse (S + sqrtOneSubFourX A) := by rw [← mul_assoc]
      _ = 0 := by rw [hprod, zero_mul]
  exact sub_eq_zero.mp hzero

/-- Real radical formula `C(z) = (1 - √(1 - 4z)) / (2z)` on `(-∞, 1/4] \ {0}` (Section 1). -/
noncomputable def catalanReal (z : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * z)) / (2 * z)

/-- The real radical function `catalanReal z = (1 - √(1 - 4z)) / (2z)` satisfies the Catalan
quadratic equation `C(z) = 1 + z C(z)^2` for all `z ≠ 0` with `4z ≤ 1`. -/
theorem catalanReal_eq_one_add_mul_sq {z : ℝ} (hz : z ≠ 0) (h4z : 4 * z ≤ 1) :
    catalanReal z = 1 + z * catalanReal z ^ 2 := by
  unfold catalanReal
  have hnonneg : 0 ≤ 1 - 4 * z := by linarith
  have hsq : Real.sqrt (1 - 4 * z) ^ 2 = 1 - 4 * z := Real.sq_sqrt hnonneg
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  field_simp [h2z]
  linear_combination -hsq

/-- For `z ≠ 0` and `4z ≤ 1`, `catalanReal z = 1 / (1 - z · catalanReal z)`. -/
theorem catalanReal_eq_one_div_one_sub {z : ℝ} (hz : z ≠ 0) (h4z : 4 * z ≤ 1) :
    catalanReal z = 1 / (1 - z * catalanReal z) := by
  have hquad := catalanReal_eq_one_add_mul_sq hz h4z
  have hmul : catalanReal z * (1 - z * catalanReal z) = 1 := by
    calc
      catalanReal z * (1 - z * catalanReal z) =
          catalanReal z - z * catalanReal z ^ 2 := by ring
      _ = (1 + z * catalanReal z ^ 2) - z * catalanReal z ^ 2 := by nth_rw 1 [hquad]
      _ = 1 := by ring
  exact eq_one_div_of_mul_eq_one_left hmul

/-- **Iterated continued-fraction representation of `C(z)`** (Section 1):
`catalanGF A` equals the formal Stieltjes continued fraction
`1 / (1 - z / (1 - z / (1 - ⋯))) = PowerSeries.sFraction (fun _ ↦ 1)`. -/
theorem catalanGF_eq_sFraction (A : Type*) [CommRing A] :
    catalanGF A = PowerSeries.sFraction (fun _ ↦ (1 : A)) := by
  have hg : ∀ k : ℕ, (fun _ ↦ catalanGF A) k *
      (1 - PowerSeries.C ((fun _ : ℕ ↦ (1 : A)) k) * PowerSeries.X *
        (fun _ ↦ catalanGF A) (k + 1)) = 1 := by
    intro _
    simpa using catalanGF_mul_one_sub_X_mul A
  exact PowerSeries.eq_sFraction_of_shift hg

/-! ### Catalan words and height-indexed suffixes -/

/-- A **Catalan word** of length `n` over `{1, 2, 3, …}` (Section 1): a sequence `a₁ a₂ … aₙ`
such that every letter satisfies `1 ≤ aᵢ`, the initial letter (when `n ≥ 1`) satisfies `a₁ = 1`,
and adjacent letters satisfy `aᵢ₊₁ ≤ aᵢ + 1`. -/
@[ext]
structure CatalanWord (n : ℕ) where
  /-- Underlying list of letters `a₁, …, aₙ`. -/
  letters : List ℕ
  /-- Word length is `n`. -/
  length_eq : letters.length = n
  /-- Every letter belongs to `{1, 2, 3, …}`. -/
  one_le_of_mem : ∀ a ∈ letters, 1 ≤ a
  /-- Initial letter is `1` whenever the word is nonempty. -/
  head_eq_one : ∀ h : letters ≠ [], letters.head h = 1
  /-- Step growth constraint `aᵢ₊₁ ≤ aᵢ + 1`. -/
  step_le : letters.IsChain (fun a b ↦ b ≤ a + 1)

instance instDecidableEqCatalanWord (n : ℕ) : DecidableEq (CatalanWord n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.letters = w₂.letters) CatalanWord.ext_iff.symm

/-- Height-`j` Catalan word suffix condition corresponding to the forward-step labels of a
Dyck path starting at height `j`: either empty, or starting with `1 ≤ a ≤ j + 1` followed by a
height-`a` Catalan word suffix. -/
def IsCatalanWordFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | j, a :: rest => (1 ≤ a ∧ a ≤ j + 1) ∧ IsCatalanWordFrom a rest

@[simp]
theorem isCatalanWordFrom_nil (j : ℕ) : IsCatalanWordFrom j [] := trivial

@[simp]
theorem isCatalanWordFrom_cons (j a : ℕ) (rest : List ℕ) :
    IsCatalanWordFrom j (a :: rest) ↔ (1 ≤ a ∧ a ≤ j + 1) ∧ IsCatalanWordFrom a rest :=
  Iff.rfl

theorem isCatalanWordFrom_iff_chain :
    ∀ {a : ℕ} {rest : List ℕ},
      IsCatalanWordFrom a rest ↔
        (∀ b ∈ rest, 1 ≤ b) ∧ (a :: rest).IsChain (fun x y ↦ y ≤ x + 1)
  | _, [] => by simp
  | a, b :: rest => by
    rw [isCatalanWordFrom_cons, List.isChain_cons_cons]
    constructor
    · rintro ⟨⟨hb1, hba⟩, hrest⟩
      obtain ⟨hpos, hch⟩ := isCatalanWordFrom_iff_chain.mp hrest
      exact ⟨fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hb1
        · exact hpos c hc', hba, hch⟩
    · rintro ⟨hpos, hba, hch⟩
      have hb1 : 1 ≤ b := hpos b List.mem_cons_self
      exact ⟨⟨hb1, hba⟩,
        isCatalanWordFrom_iff_chain.mpr
          ⟨fun c hc ↦ hpos c (List.mem_cons_of_mem b hc), hch⟩⟩

/-- At starting height `0`, `IsCatalanWordFrom 0 w` is equivalent to the defining Catalan-word
conditions (`1 ≤ aᵢ`, initial letter `1`, and `aᵢ₊₁ ≤ aᵢ + 1`). -/
theorem isCatalanWordFrom_zero_iff (w : List ℕ) :
    IsCatalanWordFrom 0 w ↔
      (∀ a ∈ w, 1 ≤ a) ∧ (∀ h : w ≠ [], w.head h = 1) ∧ w.IsChain (fun x y ↦ y ≤ x + 1) := by
  cases w with
  | nil => simp
  | cons a rest =>
    rw [isCatalanWordFrom_cons]
    constructor
    · rintro ⟨⟨ha1, ha_le⟩, hrest⟩
      have ha_eq : a = 1 := by omega
      subst ha_eq
      obtain ⟨hpos, hch⟩ := isCatalanWordFrom_iff_chain.mp hrest
      refine ⟨fun c hc ↦ ?_, fun _ ↦ rfl, hch⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact le_refl 1
      · exact hpos c hc'
    · rintro ⟨hpos, hhead, hch⟩
      have ha_eq : a = 1 := hhead (List.cons_ne_nil a rest)
      subst ha_eq
      refine ⟨⟨le_refl 1, le_refl 1⟩, isCatalanWordFrom_iff_chain.mpr ⟨?_, hch⟩⟩
      exact fun c hc ↦ hpos c (List.mem_cons_of_mem 1 hc)

/-- Every letter in a height-`j` Catalan word suffix `w` satisfies `1 ≤ b ∧ b ≤ j + w.length`. -/
theorem bounds_of_isCatalanWordFrom :
    ∀ {j : ℕ} {w : List ℕ}, IsCatalanWordFrom j w → ∀ b ∈ w, 1 ≤ b ∧ b ≤ j + w.length
  | _, [], _, _, hb => by simp at hb
  | j, a :: rest, ⟨⟨ha1, ha_le⟩, hrest⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨ha1, by simp; omega⟩
    · obtain ⟨hb1, hb_le⟩ := bounds_of_isCatalanWordFrom hrest b hb'
      exact ⟨hb1, by simp; omega⟩

/-- Every letter of a `CatalanWord n` satisfies `a ≤ n`. -/
theorem CatalanWord.le_length_of_mem {n : ℕ} (w : CatalanWord n) {a : ℕ} (ha : a ∈ w.letters) :
    a ≤ n := by
  have hz : IsCatalanWordFrom 0 w.letters :=
    (isCatalanWordFrom_zero_iff w.letters).mpr ⟨w.one_le_of_mem, w.head_eq_one, w.step_le⟩
  have hb := (bounds_of_isCatalanWordFrom hz a ha).2
  simpa [w.length_eq] using hb

/-- Computable duplicate-free enumerator of all height-`j` Catalan word suffixes of length `n`. -/
def catalanWordListsFrom : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | j, n + 1 =>
    ((List.range (j + 1)).map (· + 1)).flatMap fun a ↦ (catalanWordListsFrom a n).map (a :: ·)

theorem mem_catalanWordListsFrom :
    ∀ (j n : ℕ) (w : List ℕ),
      w ∈ catalanWordListsFrom j n ↔ w.length = n ∧ IsCatalanWordFrom j w
  | j, 0, w => by
    cases w <;> simp [catalanWordListsFrom]
  | j, n + 1, w => by
    cases w with
    | nil => simp [catalanWordListsFrom]
    | cons a rest =>
      simp only [catalanWordListsFrom, List.mem_flatMap, List.mem_map, List.mem_range,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, isCatalanWordFrom_cons]
      constructor
      · rintro ⟨a', ⟨i, hi, rfl⟩, rest', hrest', rfl, rfl⟩
        rw [mem_catalanWordListsFrom] at hrest'
        exact ⟨hrest'.1, ⟨by omega, by omega⟩, hrest'.2⟩
      · rintro ⟨hlen, ⟨ha1, ha_le⟩, hrest⟩
        refine ⟨a, ⟨a - 1, by omega, by omega⟩, rest, ?_, rfl, rfl⟩
        exact (mem_catalanWordListsFrom a n rest).mpr ⟨hlen, hrest⟩

theorem nodup_catalanWordListsFrom :
    ∀ (j n : ℕ), (catalanWordListsFrom j n).Nodup
  | _, 0 => List.nodup_singleton []
  | j, n + 1 => by
    rw [catalanWordListsFrom, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (nodup_catalanWordListsFrom a n).map List.cons_injective, ?_⟩
    have hnd : ((List.range (j + 1)).map (· + 1)).Nodup :=
      List.nodup_range.map fun _ _ h ↦ by omega
    refine hnd.imp ?_
    intro a b hab
    dsimp [Function.onFun]
    rw [List.disjoint_left]
    intro w hwa hwb
    rcases List.mem_map.mp hwa with ⟨ra, _, rfl⟩
    rcases List.mem_map.mp hwb with ⟨rb, _, heq⟩
    exact hab (List.cons.inj heq).1.symm

instance instFintypeCatalanWord (n : ℕ) : Fintype (CatalanWord n) where
  elems :=
    { val := ↑((catalanWordListsFrom 0 n).pmap
        (fun w hw ↦
          let hz := (isCatalanWordFrom_zero_iff w).mp hw.2
          (⟨w, hw.1, hz.1, hz.2.1, hz.2.2⟩ : CatalanWord n))
        (fun w hw ↦ (mem_catalanWordListsFrom 0 n w).mp hw))
      nodup := Multiset.coe_nodup.mpr <|
        (nodup_catalanWordListsFrom 0 n).pmap fun _ _ _ _ h ↦ congrArg CatalanWord.letters h }
  complete w := by
    simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_pmap]
    refine ⟨w.letters, (mem_catalanWordListsFrom 0 n w.letters).mpr
      ⟨w.length_eq, (isCatalanWordFrom_zero_iff w.letters).mpr
        ⟨w.one_le_of_mem, w.head_eq_one, w.step_le⟩⟩, ?_⟩
    ext
    rfl

theorem catalanWordListsFrom_zero_three :
    catalanWordListsFrom 0 3 =
      [[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 2, 3]] := rfl

/-- Explicit enumeration of the `5` Catalan words of length `3` (`111, 112, 121, 122, 123`)
displayed in Figure 2 of `arXiv:2603.23378v2`. -/
theorem catalanWords_three_letters :
    (Finset.univ : Finset (CatalanWord 3)).image CatalanWord.letters =
      {[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 2, 3]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hmem : (∃ v : CatalanWord 3, v.letters = w) ↔ w ∈ catalanWordListsFrom 0 3 := by
    rw [mem_catalanWordListsFrom, isCatalanWordFrom_zero_iff]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.length_eq, v.one_le_of_mem, v.head_eq_one, v.step_le⟩
    · rintro ⟨hlen, h1, hhead, hstep⟩
      exact ⟨⟨w, hlen, h1, hhead, hstep⟩, rfl⟩
  rw [hmem, catalanWordListsFrom_zero_three]
  simp

/-! ### Automaton Dyck-path bijection and forward-step variable weights (Figures 2–3) -/

/-- Forward-step label sequence of a lattice path `ω`: each up-step from node `y` to `y + 1`
emits the forward label `y + 1 ∈ {1, 2, 3, …}` (Figure 2). -/
def forwardLabels {p j l : ℕ} : Combinatorics.MotzkinPath p j l → List ℕ
  | .nil _ => []
  | .cons (j := j) .up _ tail => (j + 1) :: forwardLabels tail
  | .cons .level _ tail => forwardLabels tail
  | .cons .down _ tail => forwardLabels tail

@[simp]
theorem forwardLabels_nil (j : ℕ) : forwardLabels (Combinatorics.MotzkinPath.nil j) = [] := rfl

@[simp]
theorem forwardLabels_cons_up {p j k l : ℕ}
    (hs : Combinatorics.MotzkinStep.nextHeight? j .up = some k)
    (tail : Combinatorics.MotzkinPath p k l) :
    forwardLabels (Combinatorics.MotzkinPath.cons .up hs tail) =
      (j + 1) :: forwardLabels tail := rfl

@[simp]
theorem forwardLabels_cons_down {p j k l : ℕ}
    (hs : Combinatorics.MotzkinStep.nextHeight? j .down = some k)
    (tail : Combinatorics.MotzkinPath p k l) :
    forwardLabels (Combinatorics.MotzkinPath.cons .down hs tail) = forwardLabels tail := rfl

private lemma length_and_isCatalanWordFrom_aux :
    ∀ {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l),
      ω.IsDyck → l = 0 →
      p = 2 * (forwardLabels ω).length + j ∧ IsCatalanWordFrom j (forwardLabels ω) := by
  intro p j l ω hω hl
  induction ω with
  | nil j =>
    subst hl
    simp
  | @cons p j k l s hs tail ih =>
    rw [Combinatorics.MotzkinPath.isDyck_cons] at hω
    cases s with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      obtain ⟨hp, hcat⟩ := ih hω.2 hl
      simp only [forwardLabels_cons_up, List.length_cons, isCatalanWordFrom_cons]
      exact ⟨by omega, ⟨by omega, le_refl (j + 1)⟩, hcat⟩
    | level => exact absurd rfl hω.1
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        obtain ⟨hp, hcat⟩ := ih hω.2 hl
        simp only [forwardLabels_cons_down]
        refine ⟨by omega, ?_⟩
        cases hfl : forwardLabels tail with
        | nil => simp
        | cons a rest =>
          rw [hfl] at hcat
          rw [isCatalanWordFrom_cons] at hcat ⊢
          exact ⟨⟨hcat.1.1, by omega⟩, hcat.2⟩

/-- For any Dyck path `ω : DyckPath p j 0`, `p = 2 * (forwardLabels ω.1).length + j` and
`IsCatalanWordFrom j (forwardLabels ω.1)`. -/
theorem length_and_isCatalanWordFrom_forwardLabels {p j : ℕ}
    (ω : Combinatorics.DyckPath p j 0) :
    p = 2 * (forwardLabels ω.1).length + j ∧ IsCatalanWordFrom j (forwardLabels ω.1) :=
  length_and_isCatalanWordFrom_aux ω.1 ω.2 rfl

/-- Structural reconstruction of the unique `DyckPath p j 0` from its height-`j` Catalan word
suffix `w` when `p = 2 * w.length + j`. -/
def dyckPathOfFromAux :
    ∀ (p j : ℕ) (w : List ℕ),
      p = 2 * w.length + j → IsCatalanWordFrom j w → Combinatorics.DyckPath p j 0
  | 0, 0, _, _, _ => ⟨.nil 0, Combinatorics.MotzkinPath.isDyck_nil 0⟩
  | 0, _ + 1, _, hp, _ => False.elim (by omega)
  | p + 1, j, [], hp, _ =>
    match j, hp with
    | 0, hp => False.elim (by simp at hp)
    | j' + 1, hp =>
      let sub := dyckPathOfFromAux p j' [] (by simp at hp ⊢; omega) trivial
      ⟨.cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ j') sub.1,
        (Combinatorics.MotzkinPath.isDyck_cons .down _ sub.1).mpr ⟨by decide, sub.2⟩⟩
  | p + 1, j, a :: rest, hp, hw =>
    if h_eq : a = j + 1 then
      let sub := dyckPathOfFromAux p (j + 1) rest
        (by simp at hp; omega) (h_eq ▸ hw.2)
      ⟨.cons .up (Combinatorics.MotzkinStep.nextHeight?_up j) sub.1,
        (Combinatorics.MotzkinPath.isDyck_cons .up _ sub.1).mpr ⟨by decide, sub.2⟩⟩
    else
      match j, hp, hw, h_eq with
      | 0, _, hw, h_eq => False.elim (by have := hw.1; omega)
      | j' + 1, hp, hw, h_eq =>
        have hw' : IsCatalanWordFrom j' (a :: rest) := by
          rw [isCatalanWordFrom_cons] at hw ⊢
          exact ⟨⟨hw.1.1, by omega⟩, hw.2⟩
        let sub := dyckPathOfFromAux p j' (a :: rest) (by simp at hp ⊢; omega) hw'
        ⟨.cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ j') sub.1,
          (Combinatorics.MotzkinPath.isDyck_cons .down _ sub.1).mpr ⟨by decide, sub.2⟩⟩

theorem forwardLabels_dyckPathOfFromAux :
    ∀ (p j : ℕ) (w : List ℕ) (hp : p = 2 * w.length + j) (hw : IsCatalanWordFrom j w),
      forwardLabels (dyckPathOfFromAux p j w hp hw).1 = w
  | 0, 0, w, hp, _ => by
    cases w with
    | nil => rfl
    | cons a rest => simp at hp
  | 0, _ + 1, _, hp, _ => False.elim (by omega)
  | p + 1, 0, [], hp, _ => False.elim (by simp at hp)
  | p + 1, j' + 1, [], hp, _ => by
    simp only [dyckPathOfFromAux, forwardLabels_cons_down]
    exact forwardLabels_dyckPathOfFromAux p j' [] _ trivial
  | p + 1, j, a :: rest, hp, hw => by
    unfold dyckPathOfFromAux
    split_ifs with h_eq
    · simp only [forwardLabels_cons_up]
      rw [forwardLabels_dyckPathOfFromAux p (j + 1) rest _ (h_eq ▸ hw.2), h_eq]
    · cases j with
      | zero => exact False.elim (by have := hw.1; omega)
      | succ j' =>
        simp only [forwardLabels_cons_down]
        exact forwardLabels_dyckPathOfFromAux p j' (a :: rest) _ _

theorem forwardLabels_dyckPath_injective {p j : ℕ} :
    Function.Injective (fun ω : Combinatorics.DyckPath p j 0 ↦ forwardLabels ω.1) := by
  induction p generalizing j with
  | zero =>
    intro ⟨ω₁, _⟩ ⟨ω₂, _⟩ _
    cases ω₁; cases ω₂; rfl
  | succ p ih =>
    intro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ hfl
    cases ω₁ with
    | @cons _ _ k₁ _ s₁ hs₁ t₁ =>
      obtain ⟨hs₁_ne, ht₁⟩ := (Combinatorics.MotzkinPath.isDyck_cons s₁ hs₁ t₁).mp h₁
      cases ω₂ with
      | @cons _ _ k₂ _ s₂ hs₂ t₂ =>
        obtain ⟨hs₂_ne, ht₂⟩ := (Combinatorics.MotzkinPath.isDyck_cons s₂ hs₂ t₂).mp h₂
        cases s₁ with
        | level => exact absurd rfl hs₁_ne
        | up =>
          obtain rfl : j + 1 = k₁ := Option.some.inj hs₁
          cases s₂ with
          | level => exact absurd rfl hs₂_ne
          | up =>
            obtain rfl : j + 1 = k₂ := Option.some.inj hs₂
            simp only [forwardLabels_cons_up, List.cons.injEq, true_and] at hfl
            have hsub := @ih (j + 1) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hfl
            exact Subtype.ext (congrArg (Combinatorics.MotzkinPath.cons .up rfl)
              (congrArg Subtype.val hsub))
          | down =>
            cases j with
            | zero => simp at hs₂
            | succ j' =>
              obtain rfl : j' = k₂ := Option.some.inj hs₂
              simp only [forwardLabels_cons_up, forwardLabels_cons_down] at hfl
              have hcat2 := (length_and_isCatalanWordFrom_forwardLabels ⟨t₂, ht₂⟩).2
              rw [← hfl, isCatalanWordFrom_cons] at hcat2
              omega
        | down =>
          cases j with
          | zero => simp at hs₁
          | succ j' =>
            obtain rfl : j' = k₁ := Option.some.inj hs₁
            cases s₂ with
            | level => exact absurd rfl hs₂_ne
            | up =>
              obtain rfl : j' + 1 + 1 = k₂ := Option.some.inj hs₂
              simp only [forwardLabels_cons_up, forwardLabels_cons_down] at hfl
              have hcat1 := (length_and_isCatalanWordFrom_forwardLabels ⟨t₁, ht₁⟩).2
              rw [hfl, isCatalanWordFrom_cons] at hcat1
              omega
            | down =>
              obtain rfl : j' = k₂ := Option.some.inj hs₂
              simp only [forwardLabels_cons_down] at hfl
              have hsub := @ih j' ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hfl
              exact Subtype.ext (congrArg (Combinatorics.MotzkinPath.cons .down rfl)
                (congrArg Subtype.val hsub))

/-- **Constructive bijection between automaton Dyck paths of length `2n` and Catalan words of
length `n`** (Figure 2, Section 1): recording the forward-step labels `y + 1` on the `n` up-steps
bijects `Combinatorics.DyckPath (2 * n) 0 0` onto `CatalanWord n`. -/
def dyckPathEquivCatalanWord (n : ℕ) : Combinatorics.DyckPath (2 * n) 0 0 ≃ CatalanWord n where
  toFun ω :=
    let h := length_and_isCatalanWordFrom_forwardLabels ω
    let hz := (isCatalanWordFrom_zero_iff (forwardLabels ω.1)).mp h.2
    ⟨forwardLabels ω.1, by omega, hz.1, hz.2.1, hz.2.2⟩
  invFun w :=
    dyckPathOfFromAux (2 * n) 0 w.letters (by simp [w.length_eq])
      ((isCatalanWordFrom_zero_iff w.letters).mpr ⟨w.one_le_of_mem, w.head_eq_one, w.step_le⟩)
  left_inv ω :=
    forwardLabels_dyckPath_injective (forwardLabels_dyckPathOfFromAux (2 * n) 0 _ _ _)
  right_inv w := by
    ext1
    exact forwardLabels_dyckPathOfFromAux (2 * n) 0 w.letters _ _

@[simp]
theorem letters_dyckPathEquivCatalanWord (n : ℕ) (ω : Combinatorics.DyckPath (2 * n) 0 0) :
    (dyckPathEquivCatalanWord n ω).letters = forwardLabels ω.1 := rfl

/-- Predicate stating that a Catalan word uses only forward letters `≤ m`
(Section 2: *"forward letters `> m` do not occur"*). -/
def CatalanWord.IsBounded {n : ℕ} (m : ℕ) (w : CatalanWord n) : Prop :=
  ∀ a ∈ w.letters, a ≤ m

theorem CatalanWord.isBounded_iff {n : ℕ} (m : ℕ) (w : CatalanWord n) :
    w.IsBounded m ↔ ∀ a ∈ w.letters, a ≤ m := Iff.rfl

instance instDecidableCatalanWordIsBounded {n : ℕ} (m : ℕ) (w : CatalanWord n) :
    Decidable (w.IsBounded m) :=
  inferInstanceAs (Decidable (∀ a ∈ w.letters, a ≤ m))

private lemma height_le_iff_forwardLabels_le_aux :
    ∀ {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l),
      ω.IsDyck → l = 0 → ∀ (m : ℕ),
      (∀ t : Fin (p + 1), ω.height t ≤ m) ↔ j ≤ m ∧ ∀ a ∈ forwardLabels ω, a ≤ m := by
  intro p j l ω hω hl m
  induction ω with
  | nil j =>
    subst hl
    simp
  | @cons p j k l s hs tail ih =>
    rw [Combinatorics.MotzkinPath.isDyck_cons] at hω
    cases s with
    | level => exact absurd rfl hω.1
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      rw [Fin.forall_fin_succ]
      simp only [Combinatorics.MotzkinPath.height_cons_zero,
        Combinatorics.MotzkinPath.height_cons_succ, forwardLabels_cons_up, List.mem_cons,
        forall_eq_or_imp]
      rw [ih hω.2 hl]
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        rw [Fin.forall_fin_succ]
        simp only [Combinatorics.MotzkinPath.height_cons_zero,
          Combinatorics.MotzkinPath.height_cons_succ, forwardLabels_cons_down]
        rw [ih hω.2 hl]
        constructor
        · rintro ⟨hj1, _, hfl⟩
          exact ⟨hj1, hfl⟩
        · rintro ⟨hj1, hfl⟩
          exact ⟨hj1, by omega, hfl⟩

/-- **Bounded-letter vs. bounded-height correspondence** (Section 2): under the automaton
bijection `dyckPathEquivCatalanWord`, a Catalan word avoids letters `> m` if and only if the
corresponding Dyck path has height at most `m` at every step. -/
theorem isBounded_dyckPathEquivCatalanWord_iff (n m : ℕ)
    (ω : Combinatorics.DyckPath (2 * n) 0 0) :
    (dyckPathEquivCatalanWord n ω).IsBounded m ↔
      ∀ t : Fin (2 * n + 1), ω.1.height t ≤ m := by
  unfold CatalanWord.IsBounded
  rw [letters_dyckPathEquivCatalanWord, height_le_iff_forwardLabels_le_aux ω.1 ω.2 rfl m]
  simp

/-! ### Multivariate forward-step weights and letter-frequency monomials (Figure 3) -/

/-- Multiplicative weight `∏_{k=1}^n v_{a_k}` of a Catalan word `w` assigning formal variable
`v i` to each occurrence of letter `i` (Figure 3). -/
def CatalanWord.weight {A : Type*} [CommMonoid A] (v : ℕ → A) {n : ℕ} (w : CatalanWord n) : A :=
  (w.letters.map v).prod

theorem CatalanWord.weight_def {A : Type*} [CommMonoid A] (v : ℕ → A) {n : ℕ}
    (w : CatalanWord n) :
    w.weight v = (w.letters.map v).prod := rfl

/-- Number of occurrences of letter `i` in a Catalan word `w`. -/
def CatalanWord.letterCount (i : ℕ) {n : ℕ} (w : CatalanWord n) : ℕ :=
  w.letters.count i

@[simp]
theorem CatalanWord.weight_one {A : Type*} [CommMonoid A] {n : ℕ} (w : CatalanWord n) :
    w.weight (fun _ ↦ (1 : A)) = 1 := by
  simp [CatalanWord.weight]

private lemma list_map_prod_eq_prod_Icc {A : Type*} [CommMonoid A] (v : ℕ → A) (m : ℕ) :
    ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a ∧ a ≤ m) →
      (l.map v).prod = ∏ i ∈ Finset.Icc 1 m, v i ^ l.count i
  | [], _ => by simp
  | a :: rest, h => by
    have ha := h a List.mem_cons_self
    have hrest : ∀ b ∈ rest, 1 ≤ b ∧ b ≤ m := fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.prod_cons, list_map_prod_eq_prod_Icc v m rest hrest]
    have hmem : a ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ha
    rw [← Finset.mul_prod_erase (Finset.Icc 1 m) (fun i ↦ v i ^ rest.count i) hmem,
      ← mul_assoc, ← pow_succ']
    refine Eq.symm ((Finset.mul_prod_erase (Finset.Icc 1 m)
      (fun i ↦ v i ^ (a :: rest).count i) hmem).symm.trans ?_)
    congr 1
    · simp [List.count_cons_self]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [List.count_cons_of_ne hne]

/-- **Monomial decomposition of Catalan word weights**: `w.weight v` equals the monomial
`∏_{i=1}^n v_i^{\text{count}_i(w)}` recording the exact frequency of every letter `1, …, n`. -/
theorem CatalanWord.weight_eq_prod_Icc {A : Type*} [CommMonoid A] (v : ℕ → A) {n : ℕ}
    (w : CatalanWord n) :
    w.weight v = ∏ i ∈ Finset.Icc 1 n, v i ^ w.letterCount i := by
  apply list_map_prod_eq_prod_Icc v n w.letters
  exact fun a ha ↦ ⟨w.one_le_of_mem a ha, w.le_length_of_mem ha⟩

private lemma prod_forwardLabels_eq_reverse_weight {A : Type*} [CommSemiring A] (v : ℕ → A) :
    ∀ {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l), ω.IsDyck →
      ((forwardLabels ω).map v).prod =
        ω.reverse.weight (fun _ ↦ 0) (fun y ↦ match y with | 0 => 0 | y' + 1 => v (y' + 1)) := by
  intro p j l ω hω
  induction ω with
  | nil j => simp
  | @cons p j k l s hs tail ih =>
    rw [Combinatorics.MotzkinPath.isDyck_cons] at hω
    cases s with
    | level => exact absurd rfl hω.1
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      simp only [forwardLabels_cons_up, List.map_cons, List.prod_cons, ih hω.2,
        Combinatorics.MotzkinPath.reverse_cons, Combinatorics.MotzkinStep.reverse_up,
        Combinatorics.MotzkinPath.weight_snoc, Combinatorics.MotzkinStep.weight_down, mul_comm]
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        simp only [forwardLabels_cons_down, ih hω.2,
          Combinatorics.MotzkinPath.reverse_cons, Combinatorics.MotzkinStep.reverse_down,
          Combinatorics.MotzkinPath.weight_snoc, Combinatorics.MotzkinStep.weight_up, mul_one]

/-- **Forward-step weight vs. Dyck down-step weight** (Figure 3): under
`dyckPathEquivCatalanWord`, the forward-step weight `w.weight v` of a Catalan word equals the
path weight of the corresponding `DyckPath (2 * n) 0 0` with height-`y' + 1` down-step weight
`v (y' + 1)`. -/
theorem weight_dyckPathEquivCatalanWord {A : Type*} [CommSemiring A] (v : ℕ → A) (n : ℕ)
    (ω : Combinatorics.DyckPath (2 * n) 0 0) :
    (dyckPathEquivCatalanWord n ω).weight v =
      ω.1.weight (fun _ ↦ 0) (fun y ↦ match y with | 0 => 0 | y' + 1 => v (y' + 1)) := by
  unfold CatalanWord.weight
  rw [letters_dyckPathEquivCatalanWord, prod_forwardLabels_eq_reverse_weight v ω.1 ω.2]
  have hrev := Combinatorics.MotzkinPath.prod_Icc_mul_weight_reverse
    (fun _ ↦ (0 : A)) (fun y ↦ match y with | 0 => 0 | y' + 1 => v (y' + 1)) ω.1
  have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
  rw [hIcc, Finset.prod_empty, one_mul, one_mul] at hrev
  exact hrev

/-- Weighted sum over `CatalanWord n` equals `Combinatorics.motzkinWeightSum` at length `2n`
with zero level-step weights and down-step weights `y' + 1 ↦ v (y' + 1)`. -/
theorem sum_catalanWord_weight_eq_motzkinWeightSum {A : Type*} [CommSemiring A] (v : ℕ → A)
    (n : ℕ) :
    ∑ w : CatalanWord n, w.weight v =
      Combinatorics.motzkinWeightSum (fun _ ↦ 0)
        (fun y ↦ match y with | 0 => 0 | y' + 1 => v (y' + 1)) (2 * n) 0 0 := by
  let lam : ℕ → A := fun y ↦ match y with | 0 => 0 | y' + 1 => v (y' + 1)
  rw [← Fintype.sum_equiv (dyckPathEquivCatalanWord n)
    (fun ω ↦ ω.1.weight (fun _ ↦ 0) lam) (fun w ↦ w.weight v)
    (fun ω ↦ (weight_dyckPathEquivCatalanWord v n ω).symm),
    Combinatorics.motzkinWeightSum_def]
  have hsub : ∑ x : Combinatorics.DyckPath (2 * n) 0 0, x.1.weight (fun _ ↦ 0) lam =
      ∑ ω ∈ Finset.univ.filter (fun ω : Combinatorics.MotzkinPath (2 * n) 0 0 ↦ ω.IsDyck),
        ω.weight (fun _ ↦ 0) lam := by
    refine (Finset.sum_subtype
      (Finset.univ.filter fun ω : Combinatorics.MotzkinPath (2 * n) 0 0 ↦ ω.IsDyck)
      (fun ω ↦ by simp) (fun ω ↦ ω.weight (fun _ ↦ 0) lam)).symm
  change _ = ∑ ω : Combinatorics.MotzkinPath (2 * n) 0 0, ω.weight (fun _ ↦ 0) lam
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : Combinatorics.MotzkinPath (2 * n) 0 0 ↦ ω.IsDyck)
    (fun ω ↦ ω.weight (fun _ ↦ 0) lam)]
  have hnot :
      ∑ ω ∈ Finset.univ.filter (fun ω : Combinatorics.MotzkinPath (2 * n) 0 0 ↦ ¬ ω.IsDyck),
        ω.weight (fun _ ↦ 0) lam = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    exact Combinatorics.MotzkinPath.weight_eq_zero_of_not_isDyck lam (Finset.mem_filter.mp hω).2
  rw [hnot, add_zero]

/-- Evaluates `∑ w : CatalanWord n, w.weight v` via the computable list `catalanWordListsFrom 0 n`.
-/
theorem sum_catalanWord_weight_eq_list_sum {A : Type*} [CommSemiring A] (v : ℕ → A) (n : ℕ) :
    ∑ w : CatalanWord n, w.weight v =
      ((catalanWordListsFrom 0 n).map fun l ↦ (l.map v).prod).sum := by
  have himg : (Finset.univ : Finset (CatalanWord n)).image CatalanWord.letters =
      (catalanWordListsFrom 0 n).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      mem_catalanWordListsFrom, isCatalanWordFrom_zero_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨w.length_eq, w.one_le_of_mem, w.head_eq_one, w.step_le⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨l, h1, h2, h3, h4⟩, rfl⟩⟩
  have hinj : Function.Injective (CatalanWord.letters (n := n)) :=
    fun _ _ h ↦ CatalanWord.ext h
  calc
    ∑ w : CatalanWord n, w.weight v =
        ∑ l ∈ (Finset.univ : Finset (CatalanWord n)).image CatalanWord.letters,
          (l.map v).prod := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      rfl
    _ = ∑ l ∈ (catalanWordListsFrom 0 n).toFinset, (l.map v).prod := by rw [himg]
    _ = ((catalanWordListsFrom 0 n).map fun l ↦ (l.map v).prod).sum :=
      List.sum_toFinset _ (nodup_catalanWordListsFrom 0 n)

/-- **Catalan enumeration of Catalan words and automaton Dyck paths** (Section 1, Figures 1–2):
there are `catalan n` Catalan words of length `n` and `catalan n` automaton Dyck paths of length
`2n`, matching `Fintype.card {p : DyckWord // p.semilength = n}`. -/
@[simp]
theorem card_catalanWord (n : ℕ) : Fintype.card (CatalanWord n) = catalan n := by
  have hcf : Combinatorics.dyckGeneratingSeries (fun _ ↦ (1 : ℤ)) = catalanGF ℤ := by
    rw [Combinatorics.dyckGeneratingSeries_eq_sFraction, catalanGF_eq_sFraction]
  have hcoeff := congrArg (PowerSeries.coeff n) hcf
  rw [Combinatorics.coeff_dyckGeneratingSeries, coeff_catalanGF] at hcoeff
  have hnat := sum_catalanWord_weight_eq_motzkinWeightSum (fun _ ↦ (1 : ℤ)) n
  simp only [CatalanWord.weight_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at hnat
  exact Int.ofNat.inj (hnat.trans hcoeff)

@[scoped simp]
theorem card_dyckPath_zero_zero (n : ℕ) :
    Fintype.card (Combinatorics.DyckPath (2 * n) 0 0) = catalan n := by
  rw [Fintype.card_congr (dyckPathEquivCatalanWord n), card_catalanWord]

/-- Cardinality agreement with Mathlib's `DyckWord` of semilength `n`. -/
theorem card_catalanWord_eq_card_dyckWord (n : ℕ) :
    Fintype.card (CatalanWord n) = Fintype.card {p : DyckWord // p.semilength = n} := by
  rw [card_catalanWord, DyckWord.card_dyckWord_semilength_eq_catalan]

end Papers.arxiv_2603_23378
