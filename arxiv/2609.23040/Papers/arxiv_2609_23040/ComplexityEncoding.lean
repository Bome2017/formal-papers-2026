module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.BitChunkList
public import Papers.arxiv_2609_23040.Complexity

/-!
# General Polychromatic CT Instances, Binary Encodings, and Exact Karp Reductions

This module defines the general finite-input carrier for two-wavelength polychromatic computed
tomography (`TwoWavelengthCTInstance`), canonical injective binary encodings over `Bool`, and the
exact reduction maps for Theorem 2, Proposition 1, and the multimaterial CT model of Xuanzhou
Chen and Ashwin Pananjady, *"Signal recovery in the polychromatic computed tomography model:
Injectivity and complexity"* (`arXiv:2609.23040v1`):

1. **General Two-Wavelength Polychromatic CT Carrier (`TwoWavelengthCTInstance`)**:
   - Finite-sum exponential-rational observation expressions `ExpRatSum := List (ℚ × ℚ)` evaluated
     via `evalExpRatSum L = ∑ (c, e) ∈ L, c * exp(e)`, which strictly contains every rational
     observation `q ∈ ℚ` (as `[(q, 0)]`) and represents every exact observation of Equation
     `\eqref{eq:eq:y-LHS}`.
   - General CT instances `(d, n, A, y)` with rational matrix `A : Matrix (Fin n) (Fin d) ℚ` and
     observations `y : Fin n → ExpRatSum`, defining the decision languages
     `twoWavelengthCTLanguage` and `twoMaterialDiagonalCTLanguage μ₁₁ μ₂₂`.
2. **Canonical Injective Binary Encodings**:
   - `encodeInt`, `encodeRat`, `encodeRatList`, `encodeExpRatTerm`, `encodeExpRatSum`, and
     `encodeTwoWavelengthCT`, each proved injective under standard Lean axioms.
3. **Exact Reduction Maps and Semantic Faithfulness**:
   - `partitionToTwoWavelengthCT` constructs the $(2d + 1) \times d$ instance $(A(b), y(b))$ of
     Equation `\eqref{eq:eq:y-LHS}` and satisfies `partitionToTwoWavelengthCT ds ∈
     twoWavelengthCTLanguage ↔ ds ∈ Computability.partitionLanguage`.
   - `posNatListToNonzeroRatList` reduces `Computability.posPartitionLanguage` to
     `nonzeroRatPartitionLanguage` (nonzero rational inputs as stated in Proposition 1).
-/

public section

namespace Papers.arxiv_2609_23040

open scoped BigOperators Matrix

/-! ### Section 1: General Finite-Input Two-Wavelength Polychromatic CT Carrier -/

/-- Finite formal sum of rational multiples of exponentials of rationals,
$\sum_{(c, e) \in L} c \exp(e)$. Contains all rational numbers $q \in \mathbb{Q}$ via `[(q, 0)]`
as well as every exact observation $y_i$ in Equation `\eqref{eq:eq:y-LHS}`. -/
abbrev ExpRatSum := List (ℚ × ℚ)

/-- Real evaluation of an `ExpRatSum` expression: $\sum_{(c, e) \in L} c \exp(e)$. -/
noncomputable def evalExpRatSum (L : ExpRatSum) : ℝ :=
  (L.map fun p ↦ (p.1 : ℝ) * Real.exp (p.2 : ℝ)).sum

/-- Definitional unfolding of `evalExpRatSum`. -/
lemma evalExpRatSum_def (L : ExpRatSum) :
    evalExpRatSum L = (L.map fun p ↦ (p.1 : ℝ) * Real.exp (p.2 : ℝ)).sum := by rfl

/-- Evaluation of the empty `ExpRatSum`. -/
@[simp]
lemma evalExpRatSum_nil : evalExpRatSum [] = 0 := by rfl

/-- Evaluation of a cons `ExpRatSum`. -/
@[simp]
lemma evalExpRatSum_cons (p : ℚ × ℚ) (L : ExpRatSum) :
    evalExpRatSum (p :: L) = (p.1 : ℝ) * Real.exp (p.2 : ℝ) + evalExpRatSum L := by rfl

/-- Every rational number `q : ℚ` is represented exactly by `[(q, 0)] : ExpRatSum`. -/
theorem evalExpRatSum_singleton_zero (q : ℚ) :
    evalExpRatSum [(q, 0)] = (q : ℝ) := by
  simp

/-- A general finite-input instance $(d, n, A, y)$ of the two-wavelength balanced polychromatic CT
feasibility problem, consisting of signal dimension $d$, measurement
count $n$, rational measurement matrix $A \in \mathbb{Q}^{n \times d}$, and exact observation
vector $y : \mathrm{Fin}\, n \to \mathrm{ExpRatSum}$. -/
structure TwoWavelengthCTInstance where
  /-- Ambient signal dimension $d$. -/
  d : ℕ
  /-- Number of measurements $n$. -/
  n : ℕ
  /-- Rational matrix $A \in \mathbb{Q}^{n \times d}$ whose rows are $a_1, \dots, a_n$. -/
  A : Matrix (Fin n) (Fin d) ℚ
  /-- Finite-representation target observations $y_1, \dots, y_n$. -/
  y : Fin n → ExpRatSum

/-- Real measurement vectors $a_1, \dots, a_n \in \mathbb{R}^d$ formed by the rows of `I.A`. -/
noncomputable def TwoWavelengthCTInstance.vecs (I : TwoWavelengthCTInstance) :
    Fin I.n → EuclideanSpace ℝ (Fin I.d) :=
  fun i ↦ WithLp.toLp 2 (fun k ↦ (I.A i k : ℝ))

/-- Coordinate evaluation of `I.vecs`. -/
@[simp]
lemma TwoWavelengthCTInstance.vecs_apply (I : TwoWavelengthCTInstance)
    (i : Fin I.n) (k : Fin I.d) : I.vecs i k = (I.A i k : ℝ) := by rfl

/-- Real observation vector $y \in \mathbb{R}^n$ obtained by evaluating `I.y`. -/
noncomputable def TwoWavelengthCTInstance.obs (I : TwoWavelengthCTInstance) : Fin I.n → ℝ :=
  fun i ↦ evalExpRatSum (I.y i)

/-- Coordinate evaluation of `I.obs`. -/
@[simp]
lemma TwoWavelengthCTInstance.obs_apply (I : TwoWavelengthCTInstance) (i : Fin I.n) :
    I.obs i = evalExpRatSum (I.y i) := by rfl

/-- The general decision language of two-wavelength polychromatic CT feasibility
(`\label{eq:model-simple}`, Theorem 2 `\label{thm:NP-hard}`): all instances $(d, n, A, y)$
admitting consistent signals $x_1^*, x_2^* \in \mathbb{R}^d$. -/
def twoWavelengthCTLanguage : Set TwoWavelengthCTInstance :=
  {I : TwoWavelengthCTInstance | HasConsistentTwoWavelengthSolution I.vecs I.obs}

/-- Membership characterization for `twoWavelengthCTLanguage`. -/
@[simp]
lemma mem_twoWavelengthCTLanguage_iff (I : TwoWavelengthCTInstance) :
    I ∈ twoWavelengthCTLanguage ↔ HasConsistentTwoWavelengthSolution I.vecs I.obs := by rfl

/-- The general decision language of two-wavelength, two-material diagonal CT feasibility with
absorption coefficients $\mu_{1,1}, \mu_{2,2} \in \mathbb{R}$. -/
def twoMaterialDiagonalCTLanguage (μ₁₁ μ₂₂ : ℝ) : Set TwoWavelengthCTInstance :=
  {I : TwoWavelengthCTInstance |
    HasConsistentTwoMaterialDiagonalSolution μ₁₁ μ₂₂ I.vecs I.obs}

/-- Membership characterization for `twoMaterialDiagonalCTLanguage`. -/
@[simp]
lemma mem_twoMaterialDiagonalCTLanguage_iff (μ₁₁ μ₂₂ : ℝ) (I : TwoWavelengthCTInstance) :
    I ∈ twoMaterialDiagonalCTLanguage μ₁₁ μ₂₂ ↔
      HasConsistentTwoMaterialDiagonalSolution μ₁₁ μ₂₂ I.vecs I.obs := by rfl

/-- When $\mu_{1,1} \neq 0$ and $\mu_{2,2} \neq 0$, the multimaterial diagonal CT language
coincides exactly with `twoWavelengthCTLanguage`. -/
theorem twoMaterialDiagonalCTLanguage_eq_twoWavelengthCTLanguage {μ₁₁ μ₂₂ : ℝ}
    (hμ₁ : μ₁₁ ≠ 0) (hμ₂ : μ₂₂ ≠ 0) :
    twoMaterialDiagonalCTLanguage μ₁₁ μ₂₂ = twoWavelengthCTLanguage := by
  ext I
  simp only [mem_twoMaterialDiagonalCTLanguage_iff, mem_twoWavelengthCTLanguage_iff]
  exact hasConsistentTwoMaterialDiagonalSolution_iff hμ₁ hμ₂ I.vecs I.obs

/-! ### Section 2: Canonical Injective Binary Encodings -/

/-- Canonical sign-magnitude binary encoding of integers `ℤ → List Bool`:
`Int.ofNat n ↦ false :: encodeBinaryNat n`, `Int.negSucc n ↦ true :: encodeBinaryNat n`. -/
def encodeInt : ℤ → List Bool
  | Int.ofNat n => false :: Computability.encodeBinaryNat n
  | Int.negSucc n => true :: Computability.encodeBinaryNat n

/-- Evaluation of `encodeInt` on nonnegative integers `(n : ℤ)`. -/
@[simp]
lemma encodeInt_natCast (n : ℕ) :
    encodeInt (n : ℤ) = false :: Computability.encodeBinaryNat n := by rfl

/-- Evaluation of `encodeInt` on negative integers `Int.negSucc n`. -/
@[simp]
lemma encodeInt_negSucc (n : ℕ) :
    encodeInt (Int.negSucc n) = true :: Computability.encodeBinaryNat n := by rfl

/-- Encoding of `0 : ℤ`. -/
lemma encodeInt_zero : encodeInt 0 = [false] := by
  change encodeInt (0 : ℕ) = [false]
  rw [encodeInt_natCast, Computability.encodeBinaryNat_zero]

/-- Encoding of `1 : ℤ`. -/
lemma encodeInt_one : encodeInt 1 = false :: Computability.encodeBinaryNat 1 := by rfl

/-- Encoding of `-1 : ℤ`. -/
lemma encodeInt_neg_one : encodeInt (-1) = [true] := by
  change encodeInt (Int.negSucc 0) = [true]
  rw [encodeInt_negSucc, Computability.encodeBinaryNat_zero]

/-- Explicit formula for `encodeInt (-(n : ℤ))` in terms of `n = 0` and `n - 1`. -/
lemma encodeInt_neg_natCast (n : ℕ) :
    encodeInt (-(n : ℤ)) =
      if n = 0 then [false] else true :: Computability.encodeBinaryNat (n - 1) := by
  cases n with
  | zero => simp [encodeInt_zero]
  | succ m =>
    have hneg : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
    rw [hneg, encodeInt_negSucc]
    simp

/-- Injectivity of `encodeInt`. -/
theorem encodeInt_injective : Function.Injective encodeInt := by
  intro a b h
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m =>
      change encodeInt (n : ℤ) = encodeInt (m : ℤ) at h
      simp only [encodeInt_natCast, List.cons.injEq, true_and] at h
      exact congrArg Int.ofNat (Computability.encodeBinaryNat_injective h)
    | negSucc m =>
      change encodeInt (n : ℤ) = encodeInt (Int.negSucc m) at h
      simp [encodeInt_natCast, encodeInt_negSucc] at h
  | negSucc n =>
    cases b with
    | ofNat m =>
      change encodeInt (Int.negSucc n) = encodeInt (m : ℤ) at h
      simp [encodeInt_natCast, encodeInt_negSucc] at h
    | negSucc m =>
      simp only [encodeInt_negSucc, List.cons.injEq, true_and] at h
      exact congrArg Int.negSucc (Computability.encodeBinaryNat_injective h)

/-- Canonical binary encoding of a rational number `q : ℚ` via its reduced numerator and
denominator packed with `Computability.encodeBitChunks`. -/
def encodeRat (q : ℚ) : List Bool :=
  Computability.encodeBitChunks [encodeInt q.num, Computability.encodeBinaryNat q.den]

/-- Definitional unfolding of `encodeRat`. -/
lemma encodeRat_def (q : ℚ) :
    encodeRat q =
      Computability.encodeBitChunks [encodeInt q.num, Computability.encodeBinaryNat q.den] := by
  rfl

/-- Injectivity of `encodeRat`. -/
theorem encodeRat_injective : Function.Injective encodeRat := by
  intro q₁ q₂ h
  have hchunks := Computability.encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hchunks
  exact Rat.ext (encodeInt_injective hchunks.1) (Computability.encodeBinaryNat_injective hchunks.2)

/-- Encoding of a natural number cast to `ℚ`. -/
lemma encodeRat_natCast (n : ℕ) :
    encodeRat (n : ℚ) =
      Computability.encodeBitChunks
        [false :: Computability.encodeBinaryNat n, Computability.encodeBinaryNat 1] := by
  rw [encodeRat_def, Rat.num_natCast, Rat.den_natCast, encodeInt_natCast]

/-- Encoding of a negated natural number `-(n : ℚ)`. -/
lemma encodeRat_neg_natCast (n : ℕ) :
    encodeRat (-(n : ℚ)) =
      Computability.encodeBitChunks [encodeInt (-(n : ℤ)), Computability.encodeBinaryNat 1] := by
  rw [encodeRat_def, Rat.neg_num, Rat.neg_den, Rat.num_natCast, Rat.den_natCast]

/-- Encoding of `-((S : ℚ) / 2)` split by parity of `S : ℕ`. -/
lemma encodeRat_neg_natCast_div_two (S : ℕ) :
    encodeRat (-((S : ℚ) / 2)) =
      if S % 2 = 1 then
        Computability.encodeBitChunks [encodeInt (-(S : ℤ)), Computability.encodeBinaryNat 2]
      else
        Computability.encodeBitChunks
          [encodeInt (-((S / 2 : ℕ) : ℤ)), Computability.encodeBinaryNat 1] := by
  split_ifs with hodd
  · have hcop : Nat.Coprime S 2 := by
      have hg : Nat.gcd S 2 = Nat.gcd (S % 2) 2 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [Nat.Coprime, hg, hodd]
      decide
    let q : ℚ :=
      { num := -(S : ℤ)
        den := 2
        den_nz := by decide
        reduced := by simpa [Int.natAbs_neg] using hcop }
    have hq : -((S : ℚ) / 2) = q := by
      have hdiv := Rat.num_div_den q
      have hnum : (q.num : ℚ) = -(S : ℚ) := by simp [q]
      have hden : (q.den : ℚ) = 2 := by simp [q]
      rw [hnum, hden] at hdiv
      linarith
    rw [hq, encodeRat_def]
  · have heven : 2 * (S / 2) = S := by omega
    have hq : -((S : ℚ) / 2) = -((S / 2 : ℕ) : ℚ) := by
      have hS : (S : ℚ) = 2 * ((S / 2 : ℕ) : ℚ) := by exact_mod_cast heven.symm
      rw [hS]
      ring
    rw [hq, encodeRat_neg_natCast]

/-- Canonical binary encoding of a list of rationals `List ℚ`. -/
def encodeRatList (qs : List ℚ) : List Bool :=
  Computability.encodeBitChunks (qs.map encodeRat)

/-- Definitional unfolding of `encodeRatList`. -/
lemma encodeRatList_def (qs : List ℚ) :
    encodeRatList qs = Computability.encodeBitChunks (qs.map encodeRat) := by rfl

/-- Injectivity of `encodeRatList`. -/
theorem encodeRatList_injective : Function.Injective encodeRatList := by
  intro qs₁ qs₂ h
  exact List.map_injective_iff.mpr encodeRat_injective (Computability.encodeBitChunks_injective h)

/-- Canonical binary encoding of one exponential-rational term `(c, e) : ℚ × ℚ`. -/
def encodeExpRatTerm (p : ℚ × ℚ) : List Bool :=
  Computability.encodeBitChunks [encodeRat p.1, encodeRat p.2]

/-- Definitional unfolding of `encodeExpRatTerm`. -/
lemma encodeExpRatTerm_def (p : ℚ × ℚ) :
    encodeExpRatTerm p = Computability.encodeBitChunks [encodeRat p.1, encodeRat p.2] := by rfl

/-- Injectivity of `encodeExpRatTerm`. -/
theorem encodeExpRatTerm_injective : Function.Injective encodeExpRatTerm := by
  intro p₁ p₂ h
  have hchunks := Computability.encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hchunks
  exact Prod.ext (encodeRat_injective hchunks.1) (encodeRat_injective hchunks.2)

/-- Canonical binary encoding of an `ExpRatSum`. -/
def encodeExpRatSum (L : ExpRatSum) : List Bool :=
  Computability.encodeBitChunks (L.map encodeExpRatTerm)

/-- Definitional unfolding of `encodeExpRatSum`. -/
lemma encodeExpRatSum_def (L : ExpRatSum) :
    encodeExpRatSum L = Computability.encodeBitChunks (L.map encodeExpRatTerm) := by rfl

/-- Injectivity of `encodeExpRatSum`. -/
theorem encodeExpRatSum_injective : Function.Injective encodeExpRatSum := by
  intro L₁ L₂ h
  exact List.map_injective_iff.mpr encodeExpRatTerm_injective
    (Computability.encodeBitChunks_injective h)

/-- Canonical binary encoding of a general `TwoWavelengthCTInstance` $(d, n, A, y)$:
packs `[encodeBinaryNat d, encodeBinaryNat n, encodeBitChunks (row-major entries of A),
encodeBitChunks (entries of y)]` via `Computability.encodeBitChunks`. -/
def encodeTwoWavelengthCT (I : TwoWavelengthCTInstance) : List Bool :=
  Computability.encodeBitChunks
    [ Computability.encodeBinaryNat I.d,
      Computability.encodeBinaryNat I.n,
      Computability.encodeBitChunks
        ((List.finRange I.n).flatMap fun i ↦
          (List.finRange I.d).map fun k ↦ encodeRat (I.A i k)),
      Computability.encodeBitChunks
        ((List.finRange I.n).map fun i ↦ encodeExpRatSum (I.y i)) ]

/-- Definitional unfolding of `encodeTwoWavelengthCT`. -/
lemma encodeTwoWavelengthCT_def (I : TwoWavelengthCTInstance) :
    encodeTwoWavelengthCT I =
      Computability.encodeBitChunks
        [ Computability.encodeBinaryNat I.d,
          Computability.encodeBinaryNat I.n,
          Computability.encodeBitChunks
            ((List.finRange I.n).flatMap fun i ↦
              (List.finRange I.d).map fun k ↦ encodeRat (I.A i k)),
          Computability.encodeBitChunks
            ((List.finRange I.n).map fun i ↦ encodeExpRatSum (I.y i)) ] := by rfl

private lemma flatMap_eq_of_const_length {α β : Type*} {L : List α} {f g : α → List β} {m : ℕ}
    (hf : ∀ x ∈ L, (f x).length = m) (hg : ∀ x ∈ L, (g x).length = m)
    (heq : L.flatMap f = L.flatMap g) : ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    simp only [List.flatMap_cons] at heq
    have hlen : (f a).length = (g a).length := by
      rw [hf a (List.mem_cons_self ..), hg a (List.mem_cons_self ..)]
    have ⟨hhead, htail⟩ := List.append_inj heq hlen
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hhead
    · exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem a hy))
        (fun y hy ↦ hg y (List.mem_cons_of_mem a hy)) htail x hmem

private lemma finRange_map_eq_iff {n : ℕ} {β : Type*} {f g : Fin n → β}
    (h : (List.finRange n).map f = (List.finRange n).map g) (i : Fin n) : f i = g i := by
  have hi : i.1 < ((List.finRange n).map f).length := by simp
  have hget := congrArg (fun L : List β ↦ L[i.1]?) h
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simp :
    i.1 < ((List.finRange n).map g).length), List.getElem_map, List.getElem_finRange,
    Option.some.injEq] at hget
  exact hget

/-- Injectivity of `encodeTwoWavelengthCT`. -/
theorem encodeTwoWavelengthCT_injective : Function.Injective encodeTwoWavelengthCT := by
  rintro ⟨d₁, n₁, A₁, y₁⟩ ⟨d₂, n₂, A₂, y₂⟩ h
  have htop := Computability.encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at htop
  rcases htop with ⟨hd, hn, hA, hy⟩
  have hd_eq : d₁ = d₂ := Computability.encodeBinaryNat_injective hd
  have hn_eq : n₁ = n₂ := Computability.encodeBinaryNat_injective hn
  subst hd_eq
  subst hn_eq
  have hA_flat := Computability.encodeBitChunks_injective hA
  have hA_rows : ∀ i ∈ List.finRange n₁,
      ((List.finRange d₁).map fun k ↦ encodeRat (A₁ i k)) =
        ((List.finRange d₁).map fun k ↦ encodeRat (A₂ i k)) :=
    flatMap_eq_of_const_length (m := d₁) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hA_flat
  have hA_eq : A₁ = A₂ := by
    ext i k
    exact encodeRat_injective
      (finRange_map_eq_iff (hA_rows i (List.mem_finRange i)) k)
  have hy_map := Computability.encodeBitChunks_injective hy
  have hy_eq : y₁ = y₂ := by
    funext i
    exact encodeExpRatSum_injective (finRange_map_eq_iff hy_map i)
  subst hA_eq
  subst hy_eq
  rfl

/-! ### Section 3: Genuine Equation (5) Reduction Map and Exact Semantic Faithfulness -/

/-- Genuine Karp reduction map `partitionToTwoWavelengthCT : List ℕ → TwoWavelengthCTInstance`
implementing Equation `\eqref{eq:eq:y-LHS}` of Chen–Pananjady:
- $d = \mathrm{length}(ds)$, $n = 2d + 1$;
- $A = [I_d;\, -I_d;\, \mathbf{1}^\top] \in \mathbb{Q}^{(2d+1) \times d}$;
- $y_i = \frac{1}{2} e^0 + \frac{1}{2} e^{-b_i}$ for $i < d$,
  $y_{d+i} = \frac{1}{2} e^0 + \frac{1}{2} e^{b_i}$ for $i < d$, and
  $y_{2d} = e^{-(\sum_k b_k)/2}$. -/
@[expose] def partitionToTwoWavelengthCT (ds : List ℕ) : TwoWavelengthCTInstance where
  d := ds.length
  n := 2 * ds.length + 1
  A := fun i k ↦
    if i.1 < ds.length then
      if k.1 = i.1 then 1 else 0
    else if i.1 < 2 * ds.length then
      if k.1 = i.1 - ds.length then -1 else 0
    else
      1
  y := fun i ↦
    if h₁ : i.1 < ds.length then
      [(1 / 2, 0), (1 / 2, -(ds[i.1] : ℚ))]
    else if h₂ : i.1 < 2 * ds.length then
      [(1 / 2, 0), (1 / 2, (ds[i.1 - ds.length] : ℚ))]
    else
      [(1, -((ds.sum : ℚ) / 2))]

/-- Dimension of `partitionToTwoWavelengthCT ds`. -/
@[simp]
lemma partitionToTwoWavelengthCT_d (ds : List ℕ) :
    (partitionToTwoWavelengthCT ds).d = ds.length := rfl

/-- Measurement count of `partitionToTwoWavelengthCT ds`. -/
@[simp]
lemma partitionToTwoWavelengthCT_n (ds : List ℕ) :
    (partitionToTwoWavelengthCT ds).n = 2 * ds.length + 1 := rfl

/-- Matrix entry evaluation of `partitionToTwoWavelengthCT ds`. -/
lemma partitionToTwoWavelengthCT_A_apply (ds : List ℕ)
    (i : Fin (2 * ds.length + 1)) (k : Fin ds.length) :
    (partitionToTwoWavelengthCT ds).A i k =
      if i.1 < ds.length then
        if k.1 = i.1 then 1 else 0
      else if i.1 < 2 * ds.length then
        if k.1 = i.1 - ds.length then -1 else 0
      else
        1 := rfl

/-- Observation entry evaluation of `partitionToTwoWavelengthCT ds`. -/
lemma partitionToTwoWavelengthCT_y_apply (ds : List ℕ) (i : Fin (2 * ds.length + 1)) :
    (partitionToTwoWavelengthCT ds).y i =
      if h₁ : i.1 < ds.length then
        [(1 / 2, 0), (1 / 2, -(ds[i.1] : ℚ))]
      else if h₂ : i.1 < 2 * ds.length then
        [(1 / 2, 0), (1 / 2, (ds[i.1 - ds.length] : ℚ))]
      else
        [(1, -((ds.sum : ℚ) / 2))] := rfl

/-- The real measurement rows of `partitionToTwoWavelengthCT ds` coincide identically with
`partitionReductionVec`. -/
theorem partitionToTwoWavelengthCT_vecs (ds : List ℕ) :
    (partitionToTwoWavelengthCT ds).vecs = partitionReductionVec := by
  funext (i : Fin (2 * ds.length + 1))
  ext (k : Fin ds.length)
  change ((partitionToTwoWavelengthCT ds).A i k : ℝ) = partitionReductionVec i k
  rw [partitionToTwoWavelengthCT_A_apply]
  by_cases h₁ : i.1 < ds.length
  · have hi : i = posRowIndex ⟨i.1, h₁⟩ := Fin.ext rfl
    have hrhs : partitionReductionVec i = EuclideanSpace.single ⟨i.1, h₁⟩ 1 :=
      (congrArg partitionReductionVec hi).trans (partitionReductionVec_posRowIndex ⟨i.1, h₁⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h₁ h), hrhs]
    by_cases hk : k.1 = i.1
    · have hfin : k = ⟨i.1, h₁⟩ := Fin.ext hk
      simp [hfin]
    · have hfin : k ≠ ⟨i.1, h₁⟩ := fun h ↦ hk (congrArg Fin.val h)
      simp [hk, EuclideanSpace.single, hfin]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h₁)]
    by_cases h₂ : i.1 < 2 * ds.length
    · have hi : i = negRowIndex ⟨i.1 - ds.length, by omega⟩ := by
        apply Fin.ext
        change i.1 = ds.length + (i.1 - ds.length)
        omega
      have hrhs : partitionReductionVec i =
          - EuclideanSpace.single ⟨i.1 - ds.length, by omega⟩ 1 :=
        (congrArg partitionReductionVec hi).trans
          (partitionReductionVec_negRowIndex ⟨i.1 - ds.length, by omega⟩)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h₂ h), hrhs]
      by_cases hk : k.1 = i.1 - ds.length
      · have hfin : k = ⟨i.1 - ds.length, by omega⟩ := Fin.ext hk
        simp [hfin]
      · have hfin : k ≠ ⟨i.1 - ds.length, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
        simp [hk, EuclideanSpace.single, hfin]
    · have hi : i = sumRowIndex ds.length := by
        apply Fin.ext
        change i.1 = 2 * ds.length
        omega
      have hrhs : partitionReductionVec i = allOnesVec ds.length :=
        (congrArg partitionReductionVec hi).trans (partitionReductionVec_sumRowIndex ds.length)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h₂), hrhs]
      simp [allOnesVec_apply]

private lemma sum_fin_list_nat_cast (ds : List ℕ) :
    (∑ k : Fin ds.length, (ds[k] : ℝ)) = (ds.sum : ℝ) := by
  have hnat : (∑ k : Fin ds.length, ds[k]) = ds.sum := Fin.sum_univ_getElem ds
  exact_mod_cast hnat

/-- The evaluated observations of `partitionToTwoWavelengthCT ds` coincide identically with
`partitionReductionObs (fun i : Fin ds.length ↦ (ds[i] : ℝ))`. -/
theorem partitionToTwoWavelengthCT_obs (ds : List ℕ) :
    (partitionToTwoWavelengthCT ds).obs =
      partitionReductionObs (fun i : Fin ds.length ↦ (ds[i] : ℝ)) := by
  funext (i : Fin (2 * ds.length + 1))
  change evalExpRatSum ((partitionToTwoWavelengthCT ds).y i) =
    partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ)) i
  rw [partitionToTwoWavelengthCT_y_apply]
  by_cases h₁ : i.1 < ds.length
  · have hi : i = posRowIndex ⟨i.1, h₁⟩ := Fin.ext rfl
    have hrhs : partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ)) i =
        Real.exp (- (ds[i.1] : ℝ) / 2) * Real.cosh ((ds[i.1] : ℝ) / 2) :=
      (congrArg (partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ))) hi).trans
        (partitionReductionObs_posRowIndex _ ⟨i.1, h₁⟩)
    rw [dite_eq_left h₁, hrhs]
    simp only [evalExpRatSum_cons, evalExpRatSum_nil, add_zero, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, Rat.cast_natCast, Real.exp_zero]
    have hfac := half_exp_neg_add_half_exp_neg_eq_exp_mul_cosh 0 (ds[i.1] : ℝ)
    simp only [neg_zero, Real.exp_zero, zero_add, zero_sub] at hfac
    rw [hfac]
    congr 1
    rw [neg_div, Real.cosh_neg]
  · rw [dite_eq_right h₁]
    by_cases h₂ : i.1 < 2 * ds.length
    · have hi : i = negRowIndex ⟨i.1 - ds.length, by omega⟩ := by
        apply Fin.ext
        change i.1 = ds.length + (i.1 - ds.length)
        omega
      have hrhs : partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ)) i =
          Real.exp ((ds[i.1 - ds.length] : ℝ) / 2) *
            Real.cosh ((ds[i.1 - ds.length] : ℝ) / 2) :=
        (congrArg (partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ))) hi).trans
          (partitionReductionObs_negRowIndex _ ⟨i.1 - ds.length, by omega⟩)
      rw [dite_eq_left h₂, hrhs]
      simp only [evalExpRatSum_cons, evalExpRatSum_nil, add_zero, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat, Rat.cast_zero, Rat.cast_natCast, Real.exp_zero]
      have hfac := half_exp_neg_add_half_exp_neg_eq_exp_mul_cosh 0 (-(ds[i.1 - ds.length] : ℝ))
      simp only [neg_zero, Real.exp_zero, zero_add, zero_sub, neg_neg] at hfac
      rw [hfac]
    · have hi : i = sumRowIndex ds.length := by
        apply Fin.ext
        change i.1 = 2 * ds.length
        omega
      have hrhs : partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ)) i =
          Real.exp (- (∑ k : Fin ds.length, (ds[k] : ℝ)) / 2) :=
        (congrArg (partitionReductionObs (fun j : Fin ds.length ↦ (ds[j] : ℝ))) hi).trans
          (partitionReductionObs_sumRowIndex _)
      rw [dite_eq_right h₂, hrhs]
      simp only [evalExpRatSum_cons, evalExpRatSum_nil, add_zero, Rat.cast_one, one_mul,
        Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      rw [sum_fin_list_nat_cast, neg_div]

/-- Exact semantic faithfulness of `partitionToTwoWavelengthCT`:
`partitionToTwoWavelengthCT ds ∈ twoWavelengthCTLanguage ↔ ds ∈ Computability.partitionLanguage`. -/
theorem partitionToTwoWavelengthCT_mem_iff (ds : List ℕ) :
    partitionToTwoWavelengthCT ds ∈ twoWavelengthCTLanguage ↔
      ds ∈ Computability.partitionLanguage := by
  rw [mem_twoWavelengthCTLanguage_iff]
  change HasConsistentTwoWavelengthSolution (d := ds.length) (n := 2 * ds.length + 1)
    (partitionToTwoWavelengthCT ds).vecs (partitionToTwoWavelengthCT ds).obs ↔ _
  rw [partitionToTwoWavelengthCT_vecs, partitionToTwoWavelengthCT_obs,
    theorem_2_consistent_iff_hasBalancedPartition,
    ← mem_partitionLanguage_iff_hasBalancedPartition]

/-! ### Section 4: Proposition 1 on Nonzero Rational Lists -/

/-- The Partition decision language on lists of nonzero rational numbers, matching the statement
of Proposition 1: $(b_1, \dots, b_d) \in (\mathbb{Q} \setminus \{0\})^d$
admitting a subset $S \subseteq [d]$ with $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$. -/
def nonzeroRatPartitionLanguage : Set (List ℚ) :=
  {qs : List ℚ |
    (∀ q ∈ qs, q ≠ 0) ∧ HasBalancedPartition (fun i : Fin qs.length ↦ (qs[i] : ℝ))}

/-- Membership characterization for `nonzeroRatPartitionLanguage`. -/
@[simp]
lemma mem_nonzeroRatPartitionLanguage_iff (qs : List ℚ) :
    qs ∈ nonzeroRatPartitionLanguage ↔
      (∀ q ∈ qs, q ≠ 0) ∧ HasBalancedPartition (fun i : Fin qs.length ↦ (qs[i] : ℝ)) := by rfl

/-- Reduction map from `Computability.posPartitionLanguage` (`List ℕ`) to
`nonzeroRatPartitionLanguage` (`List ℚ`), mapping valid positive lists ($d \ge 2$, $b_i \ge 1$) to
their rational casts and invalid inputs to the fixed NO-instance `[1]`. -/
def posNatListToNonzeroRatList (ds : List ℕ) : List ℚ :=
  if 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then ds.map Nat.cast else [1]

/-- Definitional unfolding of `posNatListToNonzeroRatList`. -/
lemma posNatListToNonzeroRatList_def (ds : List ℕ) :
    posNatListToNonzeroRatList ds =
      if 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then ds.map Nat.cast else [1] := by rfl

private lemma not_mem_nonzeroRatPartitionLanguage_singleton_one :
    ([1] : List ℚ) ∉ nonzeroRatPartitionLanguage := by
  intro ⟨_, S, hS⟩
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hSeq : S = {0} := by
      ext i
      fin_cases i
      simp [h0]
    have hSceq : Sᶜ = ∅ := by
      ext i
      fin_cases i
      simp [h0]
    rw [hSceq, hSeq] at hS
    simp at hS
  · have hSeq : S = ∅ := by
      ext i
      fin_cases i
      simp [h0]
    have hSceq : Sᶜ = {0} := by
      ext i
      fin_cases i
      simp [h0]
    rw [hSceq, hSeq] at hS
    simp at hS

/-- Exact semantic faithfulness of `posNatListToNonzeroRatList`:
`posNatListToNonzeroRatList ds ∈ nonzeroRatPartitionLanguage ↔
ds ∈ Computability.posPartitionLanguage`. -/
theorem posNatListToNonzeroRatList_mem_iff (ds : List ℕ) :
    posNatListToNonzeroRatList ds ∈ nonzeroRatPartitionLanguage ↔
      ds ∈ Computability.posPartitionLanguage := by
  rw [posNatListToNonzeroRatList_def, Computability.mem_posPartitionLanguage_iff]
  split_ifs with hvalid
  · constructor
    · rintro ⟨_, S, hS⟩
      refine ⟨hvalid.1, hvalid.2, (mem_partitionLanguage_iff_hasBalancedPartition ds).mpr ?_⟩
      let e : Fin (ds.map (Nat.cast : ℕ → ℚ)).length ≃ Fin ds.length :=
        finCongr (List.length_map (Nat.cast : ℕ → ℚ))
      refine ⟨S.map e.toEmbedding, ?_⟩
      have h1 : (∑ k ∈ S.map e.toEmbedding, (ds[k] : ℝ)) =
          ∑ k ∈ S, (((ds.map (Nat.cast : ℕ → ℚ))[k] : ℚ) : ℝ) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [e]
      have h2 : (∑ k ∈ (S.map e.toEmbedding)ᶜ, (ds[k] : ℝ)) =
          ∑ k ∈ Sᶜ, (((ds.map (Nat.cast : ℕ → ℚ))[k] : ℚ) : ℝ) := by
        have hcomp : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
          ext j
          simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · intro hj
            refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
            intro hmem
            exact hj ⟨e.symm j, hmem, e.apply_symm_apply j⟩
          · rintro ⟨k, hk, rfl⟩ ⟨k', hk', heq⟩
            exact hk (e.injective heq ▸ hk')
        rw [hcomp, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [e]
      rw [h1, h2, hS]
    · rintro ⟨_, _, hpart⟩
      rw [mem_nonzeroRatPartitionLanguage_iff]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
        exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hvalid.2 d hd))
      · obtain ⟨S, hS⟩ := (mem_partitionLanguage_iff_hasBalancedPartition ds).mp hpart
        let e : Fin ds.length ≃ Fin (ds.map (Nat.cast : ℕ → ℚ)).length :=
          finCongr (List.length_map (Nat.cast : ℕ → ℚ)).symm
        refine ⟨S.map e.toEmbedding, ?_⟩
        have h1 : (∑ k ∈ S.map e.toEmbedding, (((ds.map (Nat.cast : ℕ → ℚ))[k] : ℚ) : ℝ)) =
            ∑ k ∈ S, (ds[k] : ℝ) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [e]
        have h2 : (∑ k ∈ (S.map e.toEmbedding)ᶜ, (((ds.map (Nat.cast : ℕ → ℚ))[k] : ℚ) : ℝ)) =
            ∑ k ∈ Sᶜ, (ds[k] : ℝ) := by
          have hcomp : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
            ext j
            simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · intro hj
              refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
              intro hmem
              exact hj ⟨e.symm j, hmem, e.apply_symm_apply j⟩
            · rintro ⟨k, hk, rfl⟩ ⟨k', hk', heq⟩
              exact hk (e.injective heq ▸ hk')
          rw [hcomp, Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [e]
        rw [h1, h2, hS]
  · constructor
    · intro hmem
      exact absurd hmem not_mem_nonzeroRatPartitionLanguage_singleton_one
    · rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ hvalid

end Papers.arxiv_2609_23040

end
