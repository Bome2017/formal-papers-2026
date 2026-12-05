module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.PauliBloch
public import Papers.arxiv_2607_24987.CliffordSymplectic

/-!
# Examples, Counterexamples, Pentagon Identity, and Three-Qubit Invariants

Formalizes the concrete examples, counterexamples, two-qubit pentagon identity, and three-qubit
28-subset enumeration of `arXiv:2607.24987v1`.

## Main declarations
- `IsMutuallyAnticomm`, `IsMaxAnticomm`, `card_le_two_mul_add_one_of_isMutuallyAnticomm`:
  mutually anti-commuting Pauli subsets and the `2 * n + 1` cardinality upper bound.
- `naiveThreeQubitSet`, `naiveDraftRho`, `naiveRepairedState`, `maxAnticommSet`,
  `prop_naive_generalisation`, `exists_pure_states_bzInfo_ne_of_maxAnticomm`: three-qubit
  counterexample, draft-state errata disproofs, repaired pure state, inductive Jordan–Wigner
  family, and non-invariance of every maximal anti-commuting subset for $n \ge 3$.
- `pentagonSet`, `pentagonPurityPair`, `pentagonSet_eq_finsetJCircle`, `bzInfo_pentagonSet`,
  `isPurityInvariant_pentagonSet`: two-qubit pentagon identity.
- `appHTable3`, `appHTable3_bijective`, `card_purityPair_three`, `appHTable3_finsetJCircle_card`,
  `appHTable3_row1_finsetJCircle`: complete enumeration of the 28 three-qubit purity invariants.

## Source correspondence
- `Background.tex:22-25` (Eq. (2)), `ExplicitConstruction.tex:18-27` (Eq. (3)): `pentagonSet`,
  `pentagonSet_eq_finsetJCircle`, `bzInfo_pentagonSet`.
- `\label{prop: naive generalisation}` (`Background.tex:34-54`): `prop_naive_generalisation`,
  `exists_pure_states_bzInfo_ne_of_maxAnticomm`, `not_isPurityInvariant_naiveThreeQubitSet`.
- `App-SubsetsForN=3.tex:1-155`: `appHTable3`, `appHTable3_bijective`, `card_purityPair_three`.

## Formalization Notes
- `Background.tex:46-49`: the displayed eight-term Bloch operator `naiveDraftRho` has positive
  coefficients on both `ZZ1` and `ZZY`, violating $(X \otimes X)(Z \otimes Z) = -(Y \otimes Y)$;
  it is neither idempotent (`naiveDraftRho_not_idempotent`) nor positive semidefinite
  (`naiveDraftRho_not_posSemidef`, `naiveDraftRho_not_isDensityMatrix`). Negating the `ZZ1` and
  `ZZY` terms yields the pure stabilizer state `naiveRepairedState`
  (`pureStateDensity_naiveRepairedState`) with zero information on `naiveThreeQubitSet`, leaving
  the proposition and its proof intact.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sympOmega_sum_smul_left {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ZMod 2) (f : ι → SympVec n) (w : SympVec n) :
    sympOmega (∑ i : ι, c i • f i) w = ∑ i : ι, c i * sympOmega (f i) w := by
  rw [← sympOmegaBilin_apply, map_sum]
  simp [sympOmegaBilin_apply]

private lemma hermPauli_apply {n : ℕ} (v : SympVec n) (y x : PauliVec n) :
    hermPauli v y x =
      if y = x + v.1 then
        Complex.I ^ (∑ i : Fin n, (v.1 i * v.2 i).val) * (-1 : ℂ) ^ (v.2 ⬝ᵥ x).val
      else 0 := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, smul_eq_mul, pauliOp_apply]
  split_ifs <;> simp

private lemma pauliVec3_eq_iff (u v : PauliVec 3) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> assumption

private lemma pauliVec_eq_add_iff {n : ℕ} (u v w : PauliVec n) : u = v + w ↔ v = u + w := by
  have hself : ∀ a b : ZMod 2, a + b + b = a := by decide
  constructor <;> rintro rfl <;> ext i <;> exact (hself _ _).symm

private lemma hermPauli3_apply (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2) (y x : PauliVec 3) :
    hermPauli (![a₀, a₁, a₂], ![b₀, b₁, b₂]) y x =
      if y 0 = x 0 + a₀ ∧ y 1 = x 1 + a₁ ∧ y 2 = x 2 + a₂ then
        Complex.I ^ ((a₀ * b₀).val + (a₁ * b₁).val + (a₂ * b₂).val) *
          (-1 : ℂ) ^ (b₀ * x 0 + b₁ * x 1 + b₂ * x 2).val
      else 0 := by
  rw [hermPauli_apply, Fin.sum_univ_three]
  simp only [pauliVec3_eq_iff, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three,
    add_assoc]

private lemma hermPauli3_mulVec_apply (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2)
    (f : PauliVec 3 → ℂ) (y : PauliVec 3) :
    (hermPauli (![a₀, a₁, a₂], ![b₀, b₁, b₂]) *ᵥ f) y =
      Complex.I ^ ((a₀ * b₀).val + (a₁ * b₁).val + (a₂ * b₂).val) *
        (-1 : ℂ) ^ (b₀ * (y 0 + a₀) + b₁ * (y 1 + a₁) + b₂ * (y 2 + a₂)).val *
        f (y + ![a₀, a₁, a₂]) := by
  rw [Matrix.mulVec, dotProduct]
  have hcongr : ∀ x : PauliVec 3,
      hermPauli (![a₀, a₁, a₂], ![b₀, b₁, b₂]) y x * f x =
        if x = y + ![a₀, a₁, a₂] then
          Complex.I ^ ((a₀ * b₀).val + (a₁ * b₁).val + (a₂ * b₂).val) *
            (-1 : ℂ) ^ (b₀ * (y 0 + a₀) + b₁ * (y 1 + a₁) + b₂ * (y 2 + a₂)).val * f x
        else 0 := fun x ↦ by
    rw [hermPauli_apply, Fin.sum_univ_three]
    by_cases hx : x = y + ![a₀, a₁, a₂]
    · have hy : y = x + ![a₀, a₁, a₂] := (pauliVec_eq_add_iff _ _ _).mpr hx
      rw [ite_eq_left hy, ite_eq_left hx, hx]
      simp [dotProduct, Fin.sum_univ_three, add_assoc, mul_assoc]
    · have hy : y ≠ x + ![a₀, a₁, a₂] := fun h ↦ hx ((pauliVec_eq_add_iff _ _ _).mp h)
      rw [ite_eq_right hy, ite_eq_right hx, zero_mul]
  simp_rw [hcongr, Finset.sum_ite_eq']
  simp

private lemma blochCoeff_pureStateDensity_eq {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (q : SympVec n) :
    blochCoeff (pureStateDensity ψ) q = RCLike.re (star ψ.ofLp ⬝ᵥ (hermPauli q *ᵥ ψ.ofLp)) := by
  rw [blochCoeff_apply]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, pureStateDensity_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 1. Mutually anti-commuting Pauli sets and general `2 * n + 1` bound -/

/-- A Pauli subset `S : Finset (SympVec n)` is *mutually anti-commuting* if any two distinct
elements in `S` anti-commute (`sympOmega u v = 1`). -/
def IsMutuallyAnticomm {n : ℕ} (S : Finset (SympVec n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sympOmega u v = 1

/-- Definitional characterization of `IsMutuallyAnticomm`. -/
theorem isMutuallyAnticomm_iff {n : ℕ} (S : Finset (SympVec n)) :
    IsMutuallyAnticomm S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sympOmega u v = 1 :=
  Iff.rfl

/-- A Pauli subset `S : Finset (SympVec n)` is *maximal anti-commuting* (unextendable) if it is
mutually anti-commuting and no element outside `S` anti-commutes with all elements of `S`. -/
def IsMaxAnticomm {n : ℕ} (S : Finset (SympVec n)) : Prop :=
  IsMutuallyAnticomm S ∧ ∀ w : SympVec n, w ∉ S → ∃ u ∈ S, sympOmega u w = 0

/-- Definitional characterization of `IsMaxAnticomm`. -/
theorem isMaxAnticomm_iff {n : ℕ} (S : Finset (SympVec n)) :
    IsMaxAnticomm S ↔
      IsMutuallyAnticomm S ∧ ∀ w : SympVec n, w ∉ S → ∃ u ∈ S, sympOmega u w = 0 :=
  Iff.rfl

private lemma linearIndependent_erase_of_isMutuallyAnticomm {n : ℕ} {S : Finset (SympVec n)}
    (hS : IsMutuallyAnticomm S) {v₀ : SympVec n} (hv₀ : v₀ ∈ S) :
    LinearIndependent (ZMod 2) (fun u : ↥(S.erase v₀) ↦ (u : SympVec n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc w
  have hsum0 : ∑ u : ↥(S.erase v₀), c u = 0 := by
    have hω := congrArg (fun x ↦ sympOmega x v₀) hc
    rw [sympOmega_zero_left, sympOmega_sum_smul_left] at hω
    have hones : ∑ u : ↥(S.erase v₀), c u * sympOmega (u : SympVec n) v₀ =
        ∑ u : ↥(S.erase v₀), c u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu := Finset.mem_erase.mp u.2
      rw [hS u.1 hu.2 v₀ hv₀ hu.1, mul_one]
    exact hones ▸ hω
  have hωw := congrArg (fun x ↦ sympOmega x (w : SympVec n)) hc
  rw [sympOmega_zero_left, sympOmega_sum_smul_left] at hωw
  have hite : ∀ u : ↥(S.erase v₀), c u * sympOmega (u : SympVec n) (w : SympVec n) =
      c u - if w = u then c u else 0 := fun u ↦ by
    by_cases huw : w = u
    · subst huw; simp [sympOmega_self]
    · have huS := (Finset.mem_erase.mp u.2).2
      have hwS := (Finset.mem_erase.mp w.2).2
      have hne : (u : SympVec n) ≠ (w : SympVec n) := fun heq ↦ huw (Subtype.ext heq).symm
      simp [huw, hS u.1 huS w.1 hwS hne]
  simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq] at hωw
  simp only [Finset.mem_univ, ↓reduceIte, hsum0, zero_sub, neg_eq_zero] at hωw
  exact hωw

/-- Every mutually anti-commuting Pauli subset `S : Finset (SympVec n)` satisfies
`S.card ≤ 2 * n + 1`. -/
theorem card_le_two_mul_add_one_of_isMutuallyAnticomm {n : ℕ} {S : Finset (SympVec n)}
    (hS : IsMutuallyAnticomm S) : S.card ≤ 2 * n + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  · have hcard := (linearIndependent_erase_of_isMutuallyAnticomm hS hv₀).fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀, finrank_sympVec n] at hcard
    omega

/-- Any mutually anti-commuting subset achieving the maximum cardinality `2 * n + 1` is
unextendable (`IsMaxAnticomm`). -/
theorem isMaxAnticomm_of_card_eq {n : ℕ} {S : Finset (SympVec n)}
    (hS : IsMutuallyAnticomm S) (hcard : S.card = 2 * n + 1) : IsMaxAnticomm S := by
  refine ⟨hS, fun w hw ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hnone' : ∀ u ∈ S, sympOmega u w = 1 :=
    fun u hu ↦ (zmod2_cases (sympOmega u w)).resolve_left (hnone u hu)
  have hmut : IsMutuallyAnticomm (insert w S) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · rw [sympOmega_comm]; exact hnone' y hyS
    · exact hnone' x hxS
    · exact hS x hxS y hyS hxy
  have hle := card_le_two_mul_add_one_of_isMutuallyAnticomm hmut
  rw [Finset.card_insert_of_notMem hw, hcard] at hle
  omega

/-! ### 2. Computational basis states and three-qubit counterexample (`Background.tex:34-54`) -/

/-- Computational basis state $|x\rangle \in (\mathbb{C}^2)^{\otimes n}$ for `x : PauliVec n`. -/
noncomputable def computationalBasisState {n : ℕ} (x : PauliVec n) :
    EuclideanSpace ℂ (PauliVec n) :=
  WithLp.toLp 2 (Pi.single x (1 : ℂ))

/-- Definitional expansion of `computationalBasisState`. -/
theorem computationalBasisState_def {n : ℕ} (x : PauliVec n) :
    computationalBasisState x = WithLp.toLp 2 (Pi.single x (1 : ℂ)) := by rfl

/-- Evaluation of `computationalBasisState x` at bitstring `y`. -/
@[simp]
theorem computationalBasisState_apply {n : ℕ} (x y : PauliVec n) :
    computationalBasisState x y = if y = x then 1 else 0 := by
  change (Pi.single x (1 : ℂ) : PauliVec n → ℂ) y = _
  rw [Pi.single_apply]

/-- Every computational basis state has unit norm. -/
@[simp]
theorem norm_computationalBasisState {n : ℕ} (x : PauliVec n) :
    ‖computationalBasisState x‖ = 1 := by
  have hsq : ‖computationalBasisState x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : PauliVec n, ‖computationalBasisState x y‖ ^ 2 = if y = x then 1 else 0 :=
      fun y ↦ by rw [computationalBasisState_apply]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  nlinarith [norm_nonneg (computationalBasisState x)]

/-- Bloch coefficients of $|0\cdots 0\rangle\langle 0\cdots 0|$: `1` for $Z$-type strings and `0`
otherwise. -/
theorem blochCoeff_computationalBasisZero {n : ℕ} (v : SympVec n) :
    blochCoeff (pureStateDensity (computationalBasisState (0 : PauliVec n))) v =
      if v.1 = 0 then 1 else 0 := by
  rw [blochCoeff_pureStateDensity_eq]
  have hdot : star (computationalBasisState (0 : PauliVec n)).ofLp ⬝ᵥ
      (hermPauli v *ᵥ (computationalBasisState (0 : PauliVec n)).ofLp) = hermPauli v 0 0 := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    change ∑ i : PauliVec n, star (computationalBasisState (0 : PauliVec n) i) *
        ∑ j : PauliVec n, hermPauli v i j * computationalBasisState (0 : PauliVec n) j = _
    simp [Finset.sum_ite_eq']
  rw [hdot, hermPauli_apply, zero_add]
  by_cases hv : v.1 = 0
  · simp [hv]
  · have hneq : (0 : PauliVec n) ≠ v.1 := Ne.symm hv
    simp [hv, hneq]

/-- Three-qubit maximal anti-commuting set
$\mathcal{S} = \{XXX, XYX, XZX, X\mathbf{1}Y, X\mathbf{1}Z, Y\mathbf{1}\mathbf{1},
Z\mathbf{1}\mathbf{1}\}$ (`Background.tex:41-42`). -/
def naiveThreeQubitSet : Finset (SympVec 3) :=
  { (![1, 1, 1], ![0, 0, 0]),
    (![1, 1, 1], ![0, 1, 0]),
    (![1, 0, 1], ![0, 1, 0]),
    (![1, 0, 1], ![0, 0, 1]),
    (![1, 0, 0], ![0, 0, 1]),
    (![1, 0, 0], ![1, 0, 0]),
    (![0, 0, 0], ![1, 0, 0]) }

/-- `naiveThreeQubitSet` has cardinality `7`. -/
theorem naiveThreeQubitSet_card : naiveThreeQubitSet.card = 7 := by decide

/-- `naiveThreeQubitSet` is mutually anti-commuting and unextendable (`IsMaxAnticomm`). -/
theorem isMaxAnticomm_naiveThreeQubitSet : IsMaxAnticomm naiveThreeQubitSet :=
  isMaxAnticomm_of_card_eq (by simp only [isMutuallyAnticomm_iff, sympOmega_def]; decide)
    naiveThreeQubitSet_card

/-- Literal draft matrix from `Background.tex:46-49`:
$\frac{1}{8}(\mathbf{1} + XX\mathbf{1} + YY\mathbf{1} + ZZ\mathbf{1} + XXY + YYY + ZZY +
\mathbf{1}\mathbf{1}Y)$ (Case 1 errata: positive sign on `ZZ1` and `ZZY` prevents positivity
and idempotence). -/
noncomputable def naiveDraftRho : Matrix (PauliVec 3) (PauliVec 3) ℂ :=
  ((8 : ℂ)⁻¹) •
    (hermPauli (0 : SympVec 3) +
      hermPauli (![1, 1, 0], ![0, 0, 0]) +
      hermPauli (![1, 1, 0], ![1, 1, 0]) +
      hermPauli (![0, 0, 0], ![1, 1, 0]) +
      hermPauli (![1, 1, 1], ![0, 0, 1]) +
      hermPauli (![1, 1, 1], ![1, 1, 1]) +
      hermPauli (![0, 0, 1], ![1, 1, 1]) +
      hermPauli (![0, 0, 1], ![0, 0, 1]))

/-- Definitional expansion of `naiveDraftRho`. -/
theorem naiveDraftRho_def :
    naiveDraftRho = ((8 : ℂ)⁻¹) •
      (hermPauli (0 : SympVec 3) +
        hermPauli (![1, 1, 0], ![0, 0, 0]) +
        hermPauli (![1, 1, 0], ![1, 1, 0]) +
        hermPauli (![0, 0, 0], ![1, 1, 0]) +
        hermPauli (![1, 1, 1], ![0, 0, 1]) +
        hermPauli (![1, 1, 1], ![1, 1, 1]) +
        hermPauli (![0, 0, 1], ![1, 1, 1]) +
        hermPauli (![0, 0, 1], ![0, 0, 1])) := by rfl

/-- `naiveDraftRho` is Hermitian. -/
theorem naiveDraftRho_isHermitian : naiveDraftRho.IsHermitian := by
  rw [naiveDraftRho_def, Matrix.IsHermitian, conjTranspose_smul,
    show star ((8 : ℂ)⁻¹) = (8 : ℂ)⁻¹ by simp]
  congr 1
  simp only [conjTranspose_add, (hermPauli_isHermitian _).eq]

/-- `naiveDraftRho` has unit trace. -/
theorem naiveDraftRho_trace : naiveDraftRho.trace = 1 := by
  rw [naiveDraftRho_def, trace_smul, smul_eq_mul]
  simp only [trace_add, trace_hermPauli]
  norm_num [show (![1, 1, 0] : PauliVec 3) ≠ 0 by decide,
    show (![0, 0, 0] : PauliVec 3) = 0 by decide,
    show (![1, 1, 1] : PauliVec 3) ≠ 0 by decide,
    show (![0, 0, 1] : PauliVec 3) ≠ 0 by decide]

private lemma naiveDraftRho_row_zero (k : PauliVec 3) :
    naiveDraftRho 0 k =
      if k = 0 then (1 / 4 : ℂ)
      else if k = ![0, 0, 1] then (-Complex.I / 4)
      else 0 := by
  have hone : (1 : Matrix (PauliVec 3) (PauliVec 3) ℂ) 0 k =
      if (0 : ZMod 2) = k 0 ∧ (0 : ZMod 2) = k 1 ∧ (0 : ZMod 2) = k 2 then 1 else 0 := by
    rw [Matrix.one_apply]; simp [pauliVec3_eq_iff]
  have hk0 : k = 0 ↔ k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 := by
    rw [pauliVec3_eq_iff]; rfl
  have hk1 : k = ![0, 0, 1] ↔ k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 := by
    rw [pauliVec3_eq_iff]; simp
  rw [naiveDraftRho_def, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.add_apply, hermPauli_zero, hone, hk0, hk1, hermPauli3_apply,
    Pi.zero_apply]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rcases zmod2_cases (k 0) with h0 | h0 <;> rcases zmod2_cases (k 1) with h1 | h1 <;>
    rcases zmod2_cases (k 2) with h2 | h2 <;>
    simp only [h0, h1, h2, add_zero, zero_add, mul_zero, mul_one, h11, hval0, hval1,
      h01, h10, and_self, and_false, false_and, ↓reduceIte, pow_zero, pow_one, hI3] <;>
    norm_num [Complex.I_sq]; ring

/-- Disproof (`Background.tex:46-49`): `naiveDraftRho` is not idempotent (`ρ² ≠ ρ`). -/
theorem naiveDraftRho_not_idempotent : naiveDraftRho * naiveDraftRho ≠ naiveDraftRho := by
  intro h
  have h00 := congr_fun₂ h 0 0
  have hlhs : (naiveDraftRho * naiveDraftRho) 0 0 = (1 / 8 : ℂ) := by
    rw [Matrix.mul_apply]
    have hcol : ∀ k : PauliVec 3, naiveDraftRho k 0 = star (naiveDraftRho 0 k) := fun k ↦ by
      simpa [conjTranspose_apply] using (congr_fun₂ naiveDraftRho_isHermitian.eq k 0).symm
    simp_rw [hcol, naiveDraftRho_row_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({0, ![0, 0, 1]} : Finset (PauliVec 3)))
      fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]]
    rw [Finset.sum_pair (by decide)]
    have hne : (![0, 0, 1] : PauliVec 3) ≠ 0 := by decide
    have hsI : star (Complex.I : ℂ) = -Complex.I := by simp
    simp only [↓reduceIte, hne, star_div₀, star_one, star_ofNat, star_neg, hsI, neg_neg]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hrhs : naiveDraftRho 0 0 = (1 / 4 : ℂ) := by rw [naiveDraftRho_row_zero]; simp
  rw [hlhs, hrhs] at h00
  norm_num at h00

private noncomputable def singletPlusI : PauliVec 3 → ℂ := fun x ↦
  if x 0 + x 1 = 1 then (-1 : ℂ) ^ (x 0).val * Complex.I ^ (x 2).val else 0

private lemma naiveDraftRho_mulVec_singletPlusI :
    naiveDraftRho *ᵥ singletPlusI = (-1 / 2 : ℂ) • singletPlusI := by
  ext y
  rw [Pi.smul_apply, smul_eq_mul, naiveDraftRho_def, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hermPauli_zero, Matrix.one_mulVec]
  simp only [Pi.add_apply, hermPauli3_mulVec_apply, singletPlusI, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rcases zmod2_cases (y 0) with h0 | h0 <;> rcases zmod2_cases (y 1) with h1 | h1 <;>
    rcases zmod2_cases (y 2) with h2 | h2 <;>
    simp only [h0, h1, h2, add_zero, zero_add, mul_zero, mul_one, one_mul, h11,
      hval0, hval1, h01, ↓reduceIte, pow_zero, pow_one, hI3] <;>
    norm_num [Complex.I_sq] <;> ring

section
open scoped ComplexOrder

/-- Disproof (`Background.tex:46-49`): `naiveDraftRho` is not positive semidefinite
(having eigenvalue `-1/2` on `singletPlusI`). -/
theorem naiveDraftRho_not_posSemidef : ¬ naiveDraftRho.PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.dotProduct_mulVec_nonneg singletPlusI
  rw [naiveDraftRho_mulVec_singletPlusI, dotProduct_smul, smul_eq_mul] at hnonneg
  have hss : star singletPlusI ⬝ᵥ singletPlusI = (4 : ℂ) := by
    simp only [dotProduct, Pi.star_apply, singletPlusI]
    have hnorm : ∀ y : PauliVec 3,
        star (if y 0 + y 1 = 1 then (-1 : ℂ) ^ (y 0).val * Complex.I ^ (y 2).val else 0) *
          (if y 0 + y 1 = 1 then (-1 : ℂ) ^ (y 0).val * Complex.I ^ (y 2).val else 0) =
          if y 0 + y 1 = 1 then (1 : ℂ) else 0 := fun y ↦ by
      by_cases hy : y 0 + y 1 = 1
      · rw [ite_eq_left hy, ite_eq_left hy]
        have hsI : star (Complex.I : ℂ) = -Complex.I := by simp
        have hval1 : (1 : ZMod 2).val = 1 := rfl
        have hval0 : (0 : ZMod 2).val = 0 := rfl
        rcases zmod2_cases (y 0) with h0 | h0 <;> rcases zmod2_cases (y 2) with h2 | h2 <;>
          simp only [h0, h2, hval0, hval1, pow_zero, pow_one, one_mul, mul_one, star_mul,
            star_one, star_neg, hsI] <;>
          norm_num [Complex.I_sq]
      · simp [hy]
    simp_rw [hnorm, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun y : PauliVec 3 ↦ y 0 + y 1 = 1).card = 4 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  rw [hss, show (-1 / 2 : ℂ) * 4 = ((-2 : ℝ) : ℂ) by norm_num] at hnonneg
  have hre : (0 : ℝ) ≤ -2 := by exact_mod_cast hnonneg
  norm_num at hre

end

/-- Disproof (`Background.tex:46-49`): `naiveDraftRho` is not a density matrix. -/
theorem naiveDraftRho_not_isDensityMatrix : ¬ naiveDraftRho.IsDensityMatrix :=
  fun hd ↦ naiveDraftRho_not_posSemidef hd.posSemidef

/-- Repaired three-qubit counterexample pure state $|\Psi^+\rangle_{12} \otimes |+i\rangle_3 =
\frac{1}{2}(|010\rangle + i|011\rangle + |100\rangle + i|101\rangle)$ (`Background.tex:46-54`). -/
noncomputable def naiveRepairedState : EuclideanSpace ℂ (PauliVec 3) :=
  WithLp.toLp 2 fun x ↦
    if x 0 + x 1 = 1 then (1 / 2 : ℂ) * Complex.I ^ (x 2).val else 0

/-- `naiveRepairedState` has unit norm (`‖naiveRepairedState‖ = 1`). -/
theorem norm_naiveRepairedState : ‖naiveRepairedState‖ = 1 := by
  have hsq : ‖naiveRepairedState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : PauliVec 3, ‖naiveRepairedState x‖ ^ 2 =
        if x 0 + x 1 = 1 then (1 / 4 : ℝ) else 0 := fun x ↦ by
      change ‖if x 0 + x 1 = 1 then (1 / 2 : ℂ) * Complex.I ^ (x 2).val else 0‖ ^ 2 = _
      split_ifs with hx
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]; norm_num
      · simp
    simp_rw [hterm]
    have hcard : (Finset.univ.filter fun x : PauliVec 3 ↦ x 0 + x 1 = 1).card = 4 := by decide
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  nlinarith [norm_nonneg naiveRepairedState]

/-- Exact Bloch decomposition of `pureStateDensity naiveRepairedState` with corrected negative
signs on `ZZ1` and `ZZY`. -/
theorem pureStateDensity_naiveRepairedState :
    pureStateDensity naiveRepairedState =
      ((8 : ℂ)⁻¹) •
        (hermPauli (0 : SympVec 3) +
          hermPauli (![1, 1, 0], ![0, 0, 0]) +
          hermPauli (![1, 1, 0], ![1, 1, 0]) -
          hermPauli (![0, 0, 0], ![1, 1, 0]) +
          hermPauli (![1, 1, 1], ![0, 0, 1]) +
          hermPauli (![1, 1, 1], ![1, 1, 1]) -
          hermPauli (![0, 0, 1], ![1, 1, 1]) +
          hermPauli (![0, 0, 1], ![0, 0, 1])) := by
  ext y x
  rw [pureStateDensity_apply, Matrix.smul_apply, smul_eq_mul]
  change (if y 0 + y 1 = 1 then (1 / 2 : ℂ) * Complex.I ^ (y 2).val else 0) *
      star (if x 0 + x 1 = 1 then (1 / 2 : ℂ) * Complex.I ^ (x 2).val else 0) = _
  have hone : (1 : Matrix (PauliVec 3) (PauliVec 3) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 then 1 else 0 := by
    rw [Matrix.one_apply]; simp [pauliVec3_eq_iff]
  simp only [Matrix.add_apply, Matrix.sub_apply, hermPauli_zero, hone, hermPauli3_apply]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsI : star (Complex.I : ℂ) = -Complex.I := by simp
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1 <;>
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 2) with hy2 | hy2 <;> rcases zmod2_cases (x 2) with hx2 | hx2 <;>
    simp only [hy0, hy1, hy2, hx0, hx1, hx2, add_zero, zero_add, mul_zero, zero_mul, mul_one,
      one_mul, h11, hval0, hval1, h01, h10, and_self, and_false, false_and,
      ↓reduceIte, pow_zero, pow_one, star_zero, star_mul, star_div₀, star_one, star_ofNat, hsI,
      hI3] <;>
    norm_num [Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- `bzInfo` vanishes on `naiveThreeQubitSet` in the state `naiveRepairedState`. -/
theorem bzInfo_naiveRepairedState_naiveThreeQubitSet :
    bzInfo (pureStateDensity naiveRepairedState) naiveThreeQubitSet = 0 := by
  rw [bzInfo_apply, pureStateDensity_naiveRepairedState]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  set supp : Finset (SympVec 3) :=
    { 0, (![1, 1, 0], ![0, 0, 0]), (![1, 1, 0], ![1, 1, 0]), (![0, 0, 0], ![1, 1, 0]),
      (![1, 1, 1], ![0, 0, 1]), (![1, 1, 1], ![1, 1, 1]), (![0, 0, 1], ![1, 1, 1]),
      (![0, 0, 1], ![0, 0, 1]) }
  have hdisj : Disjoint naiveThreeQubitSet supp := by decide
  have htr_eq : ∀ p ∈ supp, (hermPauli p * hermPauli q).trace = 0 := fun p hp ↦ by
    rw [trace_hermPauli_mul]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hp) (Finset.disjoint_left.mp hdisj hq)
  have htr : ((((8 : ℂ)⁻¹) •
      (hermPauli (0 : SympVec 3) + hermPauli (![1, 1, 0], ![0, 0, 0]) +
        hermPauli (![1, 1, 0], ![1, 1, 0]) - hermPauli (![0, 0, 0], ![1, 1, 0]) +
        hermPauli (![1, 1, 1], ![0, 0, 1]) + hermPauli (![1, 1, 1], ![1, 1, 1]) -
        hermPauli (![0, 0, 1], ![1, 1, 1]) + hermPauli (![0, 0, 1], ![0, 0, 1]))) *
      hermPauli q).trace = 0 := by
    rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    simp only [add_mul, sub_mul, trace_add, trace_sub]
    rw [htr_eq 0 (by simp [supp]), htr_eq (![1, 1, 0], ![0, 0, 0]) (by simp [supp]),
      htr_eq (![1, 1, 0], ![1, 1, 0]) (by simp [supp]),
      htr_eq (![0, 0, 0], ![1, 1, 0]) (by simp [supp]),
      htr_eq (![1, 1, 1], ![0, 0, 1]) (by simp [supp]),
      htr_eq (![1, 1, 1], ![1, 1, 1]) (by simp [supp]),
      htr_eq (![0, 0, 1], ![1, 1, 1]) (by simp [supp]),
      htr_eq (![0, 0, 1], ![0, 0, 1]) (by simp [supp])]
    simp
  rw [blochCoeff_apply, htr, map_zero, sq, zero_mul]

/-- `bzInfo` equals `1` on `naiveThreeQubitSet` in the computational basis state `|000⟩`. -/
theorem bzInfo_computationalBasisZero_naiveThreeQubitSet :
    bzInfo (pureStateDensity (computationalBasisState (0 : PauliVec 3)))
      naiveThreeQubitSet = 1 := by
  rw [bzInfo_apply]
  simp_rw [blochCoeff_computationalBasisZero]
  have hite : ∀ q : SympVec 3, (if q.1 = 0 then (1 : ℝ) else 0) ^ 2 =
      if q.1 = 0 then 1 else 0 := fun q ↦ by split_ifs <;> norm_num
  simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard1 : (Finset.filter (fun q : SympVec 3 ↦ q.1 = 0) naiveThreeQubitSet).card = 1 := by
    decide
  rw [hcard1]; norm_num

/-- `naiveThreeQubitSet` is not a purity invariant (`Background.tex:51-53`). -/
theorem not_isPurityInvariant_naiveThreeQubitSet : ¬ IsPurityInvariant naiveThreeQubitSet := by
  rw [isPurityInvariant_iff]
  rintro ⟨c, hc⟩
  have h0 := hc naiveRepairedState norm_naiveRepairedState
  have h1 := hc (computationalBasisState 0) (norm_computationalBasisState 0)
  rw [bzInfo_naiveRepairedState_naiveThreeQubitSet] at h0
  rw [bzInfo_computationalBasisZero_naiveThreeQubitSet] at h1
  linarith

/-! ### 3. Inductive Jordan–Wigner family and Proposition 1 (`prop: naive generalisation`) -/

private def prependSymp {n : ℕ} (x₀ z₀ : ZMod 2) (v : SympVec n) : SympVec (n + 1) :=
  (Fin.cons x₀ v.1, Fin.cons z₀ v.2)

private lemma sympOmega_prependSymp {n : ℕ} (x₀ z₀ x₀' z₀' : ZMod 2) (u v : SympVec n) :
    sympOmega (prependSymp x₀ z₀ u) (prependSymp x₀' z₀' v) =
      (x₀ * z₀' + z₀ * x₀') + sympOmega u v := by
  simp only [prependSymp, sympOmega_def, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

private lemma prependSymp_injective {n : ℕ} (x₀ z₀ : ZMod 2) :
    Function.Injective (prependSymp (n := n) x₀ z₀) := fun u v h ↦
  Prod.ext (by simpa [prependSymp] using congrArg (fun w : SympVec (n + 1) ↦ Fin.tail w.1) h)
    (by simpa [prependSymp] using congrArg (fun w : SympVec (n + 1) ↦ Fin.tail w.2) h)

private def liftAnticommSet {n : ℕ} (S : Finset (SympVec n)) : Finset (SympVec (n + 1)) :=
  insert (prependSymp 1 1 0) (insert (prependSymp 0 1 0) (S.image (prependSymp 1 0)))

private lemma liftAnticommSet_notMem {n : ℕ} (S : Finset (SympVec n)) :
    prependSymp (n := n) 0 1 0 ∉ S.image (prependSymp 1 0) ∧
      prependSymp (n := n) 1 1 0 ∉
        insert (prependSymp 0 1 0) (S.image (prependSymp 1 0)) := by
  refine ⟨?_, ?_⟩
  · intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩
    have h0 := congrArg (fun w : SympVec (n + 1) ↦ w.2 (0 : Fin (n + 1))) hv
    simp [prependSymp] at h0
  · intro h; rcases Finset.mem_insert.mp h with heq | him
    · have h0 := congrArg (fun w : SympVec (n + 1) ↦ w.1 (0 : Fin (n + 1))) heq
      simp [prependSymp] at h0
    · rcases Finset.mem_image.mp him with ⟨v, _, hv⟩
      have h0 := congrArg (fun w : SympVec (n + 1) ↦ w.2 (0 : Fin (n + 1))) hv
      simp [prependSymp] at h0

private lemma liftAnticommSet_card {n : ℕ} (S : Finset (SympVec n)) :
    (liftAnticommSet S).card = S.card + 2 := by
  obtain ⟨h1, h2⟩ := liftAnticommSet_notMem S
  rw [liftAnticommSet, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_image_of_injective _ (prependSymp_injective 1 0)]

private lemma isMutuallyAnticomm_liftAnticommSet {n : ℕ} {S : Finset (SympVec n)}
    (hS : IsMutuallyAnticomm S) : IsMutuallyAnticomm (liftAnticommSet S) := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · rcases Finset.mem_insert.mp hv' with rfl | hvim
      · rw [sympOmega_prependSymp]; simp
      · rcases Finset.mem_image.mp hvim with ⟨b, _, rfl⟩
        rw [sympOmega_prependSymp]; simp
  · rcases Finset.mem_insert.mp hu' with rfl | huim
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [sympOmega_prependSymp]; simp
      · rcases Finset.mem_insert.mp hv' with rfl | hvim
        · exact absurd rfl huv
        · rcases Finset.mem_image.mp hvim with ⟨b, _, rfl⟩
          rw [sympOmega_prependSymp]; simp
    · rcases Finset.mem_image.mp huim with ⟨a, ha, rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [sympOmega_prependSymp]; simp
      · rcases Finset.mem_insert.mp hv' with rfl | hvim
        · rw [sympOmega_prependSymp]; simp
        · rcases Finset.mem_image.mp hvim with ⟨b, hb, rfl⟩
          rw [sympOmega_prependSymp, hS a ha b hb (fun heq ↦ huv (by subst heq; rfl))]
          simp

/-- Two-qubit pentagon subset $\mathcal{S}^{\pentagon} = \{X\mathbf{1}, Z\mathbf{1}, YX, YY, YZ\}$
(`Background.tex:22-25`). -/
def pentagonSet : Finset (SympVec 2) :=
  { (![1, 0], ![0, 0]),
    (![0, 0], ![1, 0]),
    (![1, 1], ![1, 0]),
    (![1, 1], ![1, 1]),
    (![1, 0], ![1, 1]) }

/-- Inductive Jordan–Wigner family of maximal anti-commuting Pauli subsets of cardinality
`2 * n + 1`, anchored at `naiveThreeQubitSet` for `n = 3`. -/
def maxAnticommSet : (n : ℕ) → Finset (SympVec n)
  | 0 => {(0 : SympVec 0)}
  | 1 => {(![1], ![0]), (![1], ![1]), (![0], ![1])}
  | 2 => pentagonSet
  | 3 => naiveThreeQubitSet
  | k + 4 => liftAnticommSet (maxAnticommSet (k + 3))

/-- At `n = 3`, `maxAnticommSet 3` equals `naiveThreeQubitSet`. -/
theorem maxAnticommSet_three : maxAnticommSet 3 = naiveThreeQubitSet := by rfl

/-- `maxAnticommSet n` has cardinality `2 * n + 1` for every `n : ℕ`. -/
theorem card_maxAnticommSet (n : ℕ) : (maxAnticommSet n).card = 2 * n + 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · decide
    · decide
    · exact naiveThreeQubitSet_card
    · change (liftAnticommSet (maxAnticommSet (k + 3))).card = 2 * (k + 4) + 1
      rw [liftAnticommSet_card, ih]; omega

/-- `maxAnticommSet n` is maximal anti-commuting (`IsMaxAnticomm`) for every `n : ℕ`. -/
theorem isMaxAnticomm_maxAnticommSet (n : ℕ) : IsMaxAnticomm (maxAnticommSet n) := by
  refine isMaxAnticomm_of_card_eq ?_ (card_maxAnticommSet n)
  induction n with
  | zero => simp only [isMutuallyAnticomm_iff, sympOmega_def]; decide
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · simp only [isMutuallyAnticomm_iff, sympOmega_def]; decide
    · simp only [isMutuallyAnticomm_iff, sympOmega_def]; decide
    · exact isMaxAnticomm_naiveThreeQubitSet.1
    · exact isMutuallyAnticomm_liftAnticommSet ih

private noncomputable def tensorPlusState {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n)) :
    EuclideanSpace ℂ (PauliVec (n + 1)) :=
  WithLp.toLp 2 fun x ↦ ((Real.sqrt 2 : ℂ)⁻¹) * ψ.ofLp (Fin.tail x)

private def pauliConsEquiv (n : ℕ) : ZMod 2 × PauliVec n ≃ PauliVec (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv _ := by simp
  right_inv _ := by simp

private lemma norm_tensorPlusState {n : ℕ} {ψ : EuclideanSpace ℂ (PauliVec n)} (hψ : ‖ψ‖ = 1) :
    ‖tensorPlusState ψ‖ = 1 := by
  have hsq : ‖tensorPlusState ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (pauliConsEquiv n), Fintype.sum_prod_type]
    have hterm : ∀ b : ZMod 2, ∀ y : PauliVec n,
        ‖(tensorPlusState ψ).ofLp (pauliConsEquiv n (b, y))‖ ^ 2 =
          (2 : ℝ)⁻¹ * ‖ψ.ofLp y‖ ^ 2 := fun b y ↦ by
      change ‖((Real.sqrt 2 : ℂ)⁻¹) * ψ.ofLp (Fin.tail (Fin.cons b y : PauliVec (n + 1)))‖ ^ 2 = _
      rw [Fin.tail_cons, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hψ2 : ∑ y : PauliVec n, ‖ψ.ofLp y‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    rw [hψ2]; norm_num
  nlinarith [norm_nonneg (tensorPlusState ψ)]

private lemma hermPauli_cons {n : ℕ} (a₀ b₀ y₀ x₀ : ZMod 2) (a b y x : PauliVec n) :
    hermPauli (Fin.cons a₀ a, Fin.cons b₀ b) (Fin.cons y₀ y) (Fin.cons x₀ x) =
      pauliHermSingle a₀ b₀ y₀ x₀ * hermPauli (a, b) y x := by
  simp only [hermPauli_def, pauliHermOp_def, piKronecker_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

private lemma blochCoeff_tensorPlusState {n : ℕ} (ψ : EuclideanSpace ℂ (PauliVec n))
    (a₀ b₀ : ZMod 2) (v : SympVec n) :
    blochCoeff (pureStateDensity (tensorPlusState ψ)) (prependSymp a₀ b₀ v) =
      (if (a₀, b₀) = (1, 0) then 1 else if (a₀, b₀) = (0, 0) then 1 else 0) *
        blochCoeff (pureStateDensity ψ) v := by
  let e := pauliConsEquiv n
  have hsrt : star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
      rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _
    rw [hconj, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_ofNat]
  have htr : (pureStateDensity (tensorPlusState ψ) * hermPauli (prependSymp a₀ b₀ v)).trace =
      ((2 : ℂ)⁻¹ * ∑ y₀ : ZMod 2, ∑ x₀ : ZMod 2, pauliHermSingle a₀ b₀ y₀ x₀) *
        (pureStateDensity ψ * hermPauli v).trace := by
    conv_lhs => rw [trace]; simp only [diag_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ x₀ : ZMod 2, ∀ x : PauliVec n,
        (∑ y, pureStateDensity (tensorPlusState ψ) (e (x₀, x)) y *
          hermPauli (prependSymp a₀ b₀ v) y (e (x₀, x))) =
          ∑ y₀ : ZMod 2, ∑ y : PauliVec n,
            pureStateDensity (tensorPlusState ψ) (e (x₀, x)) (e (y₀, y)) *
              hermPauli (prependSymp a₀ b₀ v) (e (y₀, y)) (e (x₀, x)) := fun x₀ x ↦ by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ x₀ y₀ : ZMod 2, ∀ x y : PauliVec n,
        pureStateDensity (tensorPlusState ψ) (e (x₀, x)) (e (y₀, y)) *
          hermPauli (prependSymp a₀ b₀ v) (e (y₀, y)) (e (x₀, x)) =
          ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
            (pureStateDensity ψ x y * hermPauli v y x) := fun x₀ y₀ x y ↦ by
      simp only [pureStateDensity_apply, e, pauliConsEquiv, Equiv.coe_fn_mk, prependSymp,
        hermPauli_cons]
      change ((Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp (Fin.tail (Fin.cons x₀ x : PauliVec (n + 1)))) *
          star ((Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp (Fin.tail (Fin.cons y₀ y : PauliVec (n + 1)))) *
          (pauliHermSingle a₀ b₀ y₀ x₀ * hermPauli (v.1, v.2) y x) = _
      rw [Fin.tail_cons, Fin.tail_cons, star_mul, Prod.mk.eta]
      calc ((Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp x) * (star (ψ.ofLp y) * star ((Real.sqrt 2 : ℂ)⁻¹)) *
              (pauliHermSingle a₀ b₀ y₀ x₀ * hermPauli v y x)
          = (star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
              (ψ.ofLp x * star (ψ.ofLp y) * hermPauli v y x) := by ring
        _ = _ := by rw [hsrt]
    simp_rw [hinner, hterm]
    have hsplit : (∑ x₀ : ZMod 2, ∑ x : PauliVec n, ∑ y₀ : ZMod 2, ∑ y : PauliVec n,
        ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) * (pureStateDensity ψ x y * hermPauli v y x)) =
        ∑ y₀ : ZMod 2, ∑ x₀ : ZMod 2, ∑ x : PauliVec n, ∑ y : PauliVec n,
          ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
            (pureStateDensity ψ x y * hermPauli v y x) := by
      have hmid : ∀ x₀ : ZMod 2,
          (∑ x : PauliVec n, ∑ y₀ : ZMod 2, ∑ y : PauliVec n,
            ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
              (pureStateDensity ψ x y * hermPauli v y x)) =
          ∑ y₀ : ZMod 2, ∑ x : PauliVec n, ∑ y : PauliVec n,
            ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
              (pureStateDensity ψ x y * hermPauli v y x) := fun _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun x₀ _ ↦ hmid x₀, Finset.sum_comm]
    rw [hsplit]
    have hfactor : ∀ y₀ x₀ : ZMod 2,
        (∑ x : PauliVec n, ∑ y : PauliVec n, ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) *
          (pureStateDensity ψ x y * hermPauli v y x)) =
        ((2 : ℂ)⁻¹ * pauliHermSingle a₀ b₀ y₀ x₀) * (pureStateDensity ψ * hermPauli v).trace :=
      fun y₀ x₀ ↦ by
        simp_rw [← Finset.mul_sum]
        simp only [trace, diag_apply, Matrix.mul_apply]
    simp_rw [hfactor, ← Finset.sum_mul, ← Finset.mul_sum]
  have hz2sum : ∀ g : ZMod 2 → ℂ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ by
    rw [Fintype.sum_eq_add 0 1 zero_ne_one]
    intro x ⟨hx0, hx1⟩; exact absurd ((zmod2_cases x).resolve_left hx0) hx1
  have hsum_single : ((2 : ℂ)⁻¹ * ∑ y₀ : ZMod 2, ∑ x₀ : ZMod 2, pauliHermSingle a₀ b₀ y₀ x₀) =
      (((if (a₀, b₀) = (1, 0) then 1 else if (a₀, b₀) = (0, 0) then 1 else 0 : ℝ) : ℂ)) := by
    simp_rw [hz2sum]
    rcases zmod2_cases a₀ with rfl | rfl <;> rcases zmod2_cases b₀ with rfl | rfl
    · simp only [pauliHermSingle_zero_zero, pauliI_entries, Prod.mk.injEq, zero_ne_one, false_and,
        ↓reduceIte, Complex.ofReal_one]
      norm_num
    · simp only [pauliHermSingle_zero_one, pauliZ_entries, Prod.mk.injEq, zero_ne_one,
        one_ne_zero, and_false, ↓reduceIte, Complex.ofReal_zero]
      ring
    · simp only [pauliHermSingle_one_zero, pauliX_entries, ↓reduceIte, Complex.ofReal_one]
      norm_num
    · simp only [pauliHermSingle_one_one, pauliY_entries, Prod.mk.injEq, one_ne_zero, and_false,
        ↓reduceIte, Complex.ofReal_zero]
      ring
  set cR : ℝ := if (a₀, b₀) = (1, 0) then 1 else if (a₀, b₀) = (0, 0) then 1 else 0
  rw [blochCoeff_apply, htr, hsum_single, blochCoeff_apply]
  change RCLike.re ((cR : ℂ) * (pureStateDensity ψ * hermPauli v).trace) =
    cR * RCLike.re (pureStateDensity ψ * hermPauli v).trace
  simp

private lemma bzInfo_tensorPlusState_liftAnticommSet {n : ℕ}
    (ψ : EuclideanSpace ℂ (PauliVec n)) (S : Finset (SympVec n)) :
    bzInfo (pureStateDensity (tensorPlusState ψ)) (liftAnticommSet S) =
      bzInfo (pureStateDensity ψ) S := by
  obtain ⟨h1, h2⟩ := liftAnticommSet_notMem S
  rw [bzInfo_apply, liftAnticommSet, Finset.sum_insert h2, Finset.sum_insert h1,
    Finset.sum_image (fun x _ y _ hxy ↦ prependSymp_injective 1 0 hxy)]
  have hY : blochCoeff (pureStateDensity (tensorPlusState ψ)) (prependSymp 1 1 0) = 0 := by
    rw [blochCoeff_tensorPlusState]; simp
  have hZ : blochCoeff (pureStateDensity (tensorPlusState ψ)) (prependSymp 0 1 0) = 0 := by
    rw [blochCoeff_tensorPlusState]; simp
  simp only [hY, hZ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [bzInfo_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [blochCoeff_tensorPlusState]; simp

/-- `maxAnticommSet n` is not a purity invariant for any `n ≥ 3`. -/
theorem not_isPurityInvariant_maxAnticommSet {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsPurityInvariant (maxAnticommSet n) := by
  induction n, hn using Nat.le_induction with
  | base => exact not_isPurityInvariant_naiveThreeQubitSet
  | succ k hk ih =>
    rcases k with _ | _ | _ | m
    · omega
    · omega
    · omega
    · change ¬ IsPurityInvariant (liftAnticommSet (maxAnticommSet (m + 3)))
      rw [isPurityInvariant_iff]
      rintro ⟨c, hc⟩
      apply ih
      rw [isPurityInvariant_iff]
      refine ⟨c, fun ψ hψ ↦ ?_⟩
      rw [← bzInfo_tensorPlusState_liftAnticommSet ψ (maxAnticommSet (m + 3))]
      exact hc (tensorPlusState ψ) (norm_tensorPlusState hψ)

private lemma elem_eq_sum_erase_of_isMutuallyAnticomm {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (SympVec n)} (hS : IsMutuallyAnticomm S) (hcard : S.card = 2 * n + 1)
    {v : SympVec n} (hv : v ∈ S) :
    v = ∑ i : ↥(S.erase v), (i : SympVec n) := by
  have hB_card : Fintype.card ↥(S.erase v) = Module.finrank (ZMod 2) (SympVec n) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv, hcard, finrank_sympVec n]; omega
  have : Nonempty ↥(S.erase v) :=
    Fintype.card_pos_iff.mp (by rw [hB_card, finrank_sympVec]; omega)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis ↥(S.erase v) (ZMod 2) (SympVec n), ∀ i, b i = i.1 :=
    ⟨basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_erase_of_isMutuallyAnticomm hS hv) hB_card, fun i ↦ by simp⟩
  have hodd : ((2 * n - 1 : ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
      zero_add, Nat.cast_one]
  suffices h0 : v + ∑ i : ↥(S.erase v), (i : SympVec n) = 0 by
    have hadd := congrArg (· + ∑ i : ↥(S.erase v), (i : SympVec n)) h0
    have hself : ∀ x : SympVec n, x + x = 0 := fun x ↦ by
      ext m <;> exact CharTwo.add_self_eq_zero _
    simpa [add_assoc, hself] using hadd
  apply sympOmega_nondegenerate
  intro w
  have hw : w = ∑ j : ↥(S.erase v), b.repr w j • b j := (b.sum_repr w).symm
  rw [hw]
  have hsymp_w : sympOmega (v + ∑ i : ↥(S.erase v), (i : SympVec n))
      (∑ j : ↥(S.erase v), b.repr w j • b j) =
      ∑ j : ↥(S.erase v), b.repr w j *
        sympOmega (v + ∑ i : ↥(S.erase v), (i : SympVec n)) (b j) := by
    rw [sympOmega_comm, sympOmega_sum_smul_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sympOmega_comm]
  rw [hsymp_w]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj_ne : v ≠ j.1 := (Finset.mem_erase.mp j.2).1.symm
  have hjS : j.1 ∈ S := (Finset.mem_erase.mp j.2).2
  have hleft : sympOmega v (b j) = 1 := by rw [hb j]; exact hS v hv j.1 hjS hj_ne
  have hright : sympOmega (∑ i : ↥(S.erase v), (i : SympVec n)) (b j) = 1 := by
    have h1 : sympOmega (∑ i : ↥(S.erase v), (1 : ZMod 2) • (i : SympVec n)) (b j) =
        ∑ i : ↥(S.erase v), (1 : ZMod 2) * sympOmega (i : SympVec n) (b j) :=
      sympOmega_sum_smul_left (fun _ : ↥(S.erase v) ↦ 1) (fun i : ↥(S.erase v) ↦ i.1) (b j)
    simp only [one_smul, one_mul] at h1
    rw [h1]
    have hterm : ∀ i : ↥(S.erase v), sympOmega (i : SympVec n) (b j) =
        if i = j then 0 else 1 := fun i ↦ by
      rw [hb j]
      by_cases hij : i = j
      · subst hij; simp [sympOmega_self]
      · have hiS := (Finset.mem_erase.mp i.2).2
        simp [hij, hS i.1 hiS j.1 hjS (fun h ↦ hij (Subtype.ext h))]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, zero_add]
    have hones : ∀ i ∈ Finset.univ.erase j, (if i = j then (0 : ZMod 2) else 1) = 1 :=
      fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem hv, hcard]
    simpa using hodd
  have hsum : sympOmega (v + ∑ i : ↥(S.erase v), (i : SympVec n)) (b j) = 0 := by
    rw [sympOmega_add_left, hleft, hright]; decide
  rw [hsum, mul_zero]

/-- Symplectic equivalence between any two mutually anti-commuting subsets of cardinality
`2 * n + 1` (for `1 ≤ n`). -/
theorem exists_sympEquiv_of_isMutuallyAnticomm_card {n : ℕ} (hn : 1 ≤ n)
    {S₁ S₂ : Finset (SympVec n)} (hS₁ : IsMutuallyAnticomm S₁) (hS₂ : IsMutuallyAnticomm S₂)
    (hc₁ : S₁.card = 2 * n + 1) (hc₂ : S₂.card = 2 * n + 1) :
    ∃ T : SympVec n ≃ₗ[ZMod 2] SympVec n,
      (∀ u v, sympOmega (T u) (T v) = sympOmega u v) ∧ S₁.image T = S₂ := by
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hcB₁ : Fintype.card ↥(S₁.erase v₁) = Module.finrank (ZMod 2) (SympVec n) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv₁, hc₁, finrank_sympVec n]; omega
  have hcB₂ : Fintype.card ↥(S₂.erase v₂) = Module.finrank (ZMod 2) (SympVec n) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv₂, hc₂, finrank_sympVec n]; omega
  have : Nonempty ↥(S₁.erase v₁) :=
    Fintype.card_pos_iff.mp (by rw [hcB₁, finrank_sympVec]; omega)
  have : Nonempty ↥(S₂.erase v₂) :=
    Fintype.card_pos_iff.mp (by rw [hcB₂, finrank_sympVec]; omega)
  obtain ⟨b₁, hb₁⟩ : ∃ b : Module.Basis ↥(S₁.erase v₁) (ZMod 2) (SympVec n), ∀ i, b i = i.1 :=
    ⟨basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_erase_of_isMutuallyAnticomm hS₁ hv₁) hcB₁, fun i ↦ by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Module.Basis ↥(S₂.erase v₂) (ZMod 2) (SympVec n), ∀ i, b i = i.1 :=
    ⟨basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_erase_of_isMutuallyAnticomm hS₂ hv₂) hcB₂, fun i ↦ by simp⟩
  let e : ↥(S₁.erase v₁) ≃ ↥(S₂.erase v₂) := Fintype.equivOfCardEq (hcB₁.trans hcB₂.symm)
  let T : SympVec n ≃ₗ[ZMod 2] SympVec n := b₁.equiv b₂ e
  have hT_basis : ∀ i : ↥(S₁.erase v₁), T i.1 = (e i).1 := fun i ↦ by
    rw [← hb₁ i, ← hb₂ (e i)]
    simp [T]
  have hT_omega_basis : ∀ i j : ↥(S₁.erase v₁),
      sympOmega (T (b₁ i)) (T (b₁ j)) = sympOmega (b₁ i) (b₁ j) := fun i j ↦ by
    rw [hb₁ i, hb₁ j, hT_basis i, hT_basis j]
    by_cases hij : i = j
    · subst hij; simp [sympOmega_self]
    · have hij' : e i ≠ e j := fun h ↦ hij (e.injective h)
      have hb₁ : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      have hb₂ : (e i).1 ≠ (e j).1 := fun h ↦ hij' (Subtype.ext h)
      rw [hS₂ _ (Finset.mem_erase.mp (e i).2).2 _ (Finset.mem_erase.mp (e j).2).2 hb₂,
        hS₁ _ (Finset.mem_erase.mp i.2).2 _ (Finset.mem_erase.mp j.2).2 hb₁]
  have hT_omega : ∀ u v, sympOmega (T u) (T v) = sympOmega u v := by
    intro u v
    conv_lhs => rw [← b₁.sum_repr u, ← b₁.sum_repr v, map_sum, map_sum]
    conv_rhs => rw [← b₁.sum_repr u, ← b₁.sum_repr v]
    simp_rw [map_smul, sympOmega_sum_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [sympOmega_comm, sympOmega_sum_smul_left, sympOmega_comm (b₁ i), sympOmega_sum_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sympOmega_comm _ (T (b₁ i)), sympOmega_comm _ (b₁ i), hT_omega_basis i j]
  have hTv₁ : T v₁ = v₂ := by
    rw [elem_eq_sum_erase_of_isMutuallyAnticomm hn hS₁ hc₁ hv₁, map_sum]
    simp_rw [hT_basis]
    rw [Fintype.sum_equiv e _ (fun k : ↥(S₂.erase v₂) ↦ (k : SympVec n)) (fun _ ↦ rfl),
      ← elem_eq_sum_erase_of_isMutuallyAnticomm hn hS₂ hc₂ hv₂]
  have him : S₁.image T = S₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      by_cases hxv : x = v₁
      · subst hxv; rwa [hTv₁]
      · rw [hT_basis ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩]
        exact (Finset.mem_erase.mp (e ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩).2).2
    · rw [Finset.card_image_of_injective _ T.injective, hc₁, hc₂]
  exact ⟨T, hT_omega, him⟩

/-- For every `n ≥ 3`, no maximal anti-commuting Pauli subset `S : Finset (SympVec n)` of
cardinality `2 * n + 1` is a purity invariant. -/
theorem prop_naive_generalisation {n : ℕ} (hn : 3 ≤ n) (S : Finset (SympVec n))
    (hmut : IsMutuallyAnticomm S) (hcard : S.card = 2 * n + 1) : ¬ IsPurityInvariant S := by
  obtain ⟨T, hT, him⟩ := exists_sympEquiv_of_isMutuallyAnticomm_card (by omega)
    (isMaxAnticomm_maxAnticommSet n).1 hmut (card_maxAnticommSet n) hcard
  obtain ⟨U, hU⟩ := exists_clifford_of_sympEquiv T hT
  have hconj : ∀ u ∈ maxAnticommSet n,
      ∃ c : ℂ, U.1.1 * hermPauli u * U.1.1ᴴ = c • hermPauli (T u) :=
    fun u _ ↦ by
      obtain ⟨s, _, hs⟩ := conj_hermPauli_eq_sign_smul U u
      exact ⟨(s : ℂ), by rwa [hU u] at hs⟩
  have hiff := isPurityInvariant_unitary_conj_iff U.1 (maxAnticommSet n) T
    (T.injective.injOn) hconj
  rw [him] at hiff
  exact mt hiff.mp (not_isPurityInvariant_maxAnticommSet hn)

/-- Existential pure-state pair form of `prop_naive_generalisation`: for every `n ≥ 3` and every
mutually anti-commuting Pauli subset `S` of cardinality `2 * n + 1`, there exist two unit pure
states `ψ, ψ'` with distinct Brukner–Zeilinger information on `S`. -/
theorem exists_pure_states_bzInfo_ne_of_maxAnticomm {n : ℕ} (hn : 3 ≤ n) (S : Finset (SympVec n))
    (hmut : IsMutuallyAnticomm S) (hcard : S.card = 2 * n + 1) :
    ∃ ψ ψ' : EuclideanSpace ℂ (PauliVec n),
      ‖ψ‖ = 1 ∧ ‖ψ'‖ = 1 ∧
        bzInfo (pureStateDensity ψ) S ≠ bzInfo (pureStateDensity ψ') S := by
  by_contra hall
  push Not at hall
  apply prop_naive_generalisation hn S hmut hcard
  rw [isPurityInvariant_iff]
  refine ⟨bzInfo (pureStateDensity (computationalBasisState 0)) S, fun ψ hψ ↦ ?_⟩
  exact hall ψ (computationalBasisState 0) hψ (norm_computationalBasisState 0)

/-! ### 4. Two-qubit pentagon identity (`Background.tex:22-25`, `ExplicitConstruction.tex:18-27`) -/

/-- `pentagonSet` has cardinality `5`. -/
theorem pentagonSet_card : pentagonSet.card = 5 := by decide

/-- `pentagonSet` is maximal anti-commuting (`IsMaxAnticomm`). -/
theorem isMaxAnticomm_pentagonSet : IsMaxAnticomm pentagonSet :=
  isMaxAnticomm_of_card_eq (by simp only [isMutuallyAnticomm_iff, sympOmega_def]; decide)
    pentagonSet_card

/-- Canonical dual-vector pair `(u, v)` generating `pentagonSet` via `PurityPair.toData` (Eq. (3),
`ExplicitConstruction.tex:18-27`), with $\widetilde{A}_X = \langle X_1 \rangle$,
$\widetilde{A}_Z = \langle Z_1 \rangle$, $g_X^Z = X_2$, and $g_Z^X = Z_2$. -/
def pentagonPurityPair : PurityPair 2 where
  u := Pi.single 1 1
  v := Pi.single 1 1
  huv := by decide

private def pairFinsetJCircle {n : ℕ} (p : PurityPair n) : Finset (SympVec n) :=
  (Finset.univ.erase (0 : SympVec n)).filter
    fun w ↦ w.1 ⬝ᵥ w.2 + p.u ⬝ᵥ w.1 + p.v ⬝ᵥ w.2 = 0

private lemma finsetJCircle_toData_eq {n : ℕ} (hn : 1 ≤ n) (p : PurityPair n) :
    (p.toData hn).toGen.finsetJCircle = pairFinsetJCircle p := by
  ext w
  rw [GenPurityData.mem_finsetJCircle_iff, ← GenPurityData.phiZeroOne_eq_zero_iff,
    p.phiZeroOne_toData hn w]
  simp [pairFinsetJCircle, and_comm]

/-- `pentagonSet` coincides with the $J^\circ$ set generated by `pentagonPurityPair`. -/
theorem pentagonSet_eq_finsetJCircle :
    pentagonSet = (pentagonPurityPair.toData (by omega)).toGen.finsetJCircle := by
  rw [finsetJCircle_toData_eq]
  decide

/-- Two-qubit pentagon identity: $I_\psi(\mathcal{S}^{\pentagon}) = 1$ for every pure two-qubit
state `‖ψ‖ = 1`. -/
theorem bzInfo_pentagonSet {ψ : EuclideanSpace ℂ (PauliVec 2)} (hψ : ‖ψ‖ = 1) :
    bzInfo (pureStateDensity ψ) pentagonSet = 1 := by
  have hfilt : ∀ P ∈ Finset.univ.erase (0 : SympVec 2),
      (pentagonSet.filter fun v ↦ sympOmega P v = 0).card =
        if P ∈ pentagonSet then 1 else 3 := by
    simp only [sympOmega_def]; decide
  have hcomm : ∀ P ∈ Finset.univ.erase (0 : SympVec 2),
      ((subsetCommutant pentagonSet P).card : ℝ) = if P ∈ pentagonSet then 1 else 3 := by
    intro P hP
    have hsub : subsetCommutant pentagonSet P = pentagonSet.filter fun v ↦ sympOmega P v = 0 := by
      ext v; simp [mem_subsetCommutant_iff]
    rw [hsub, hfilt P hP]
    split_ifs <;> norm_num
  have hform := bzInfo_eq_subsetCommutant_formula (by omega : 1 ≤ 2) pentagonSet hψ
  have hnorm :
      (∑ P ∈ Finset.univ.erase (0 : SympVec 2), blochCoeff (pureStateDensity ψ) P ^ 2) = 3 := by
    simpa using (sum_blochCoeff_sq_pure hψ).trans (by norm_num)
  have hpent_sub : pentagonSet ⊆ Finset.univ.erase (0 : SympVec 2) :=
    fun P hP ↦ Finset.mem_erase.mpr
      ⟨fun h0 ↦ (by decide : (0 : SympVec 2) ∉ pentagonSet) (h0 ▸ hP), Finset.mem_univ P⟩
  have hsum_comm :
      (∑ P ∈ Finset.univ.erase (0 : SympVec 2),
          ((subsetCommutant pentagonSet P).card : ℝ) * blochCoeff (pureStateDensity ψ) P ^ 2) =
        3 * 3 - 2 * bzInfo (pureStateDensity ψ) pentagonSet := by
    have hsplit : ∀ P ∈ Finset.univ.erase (0 : SympVec 2),
        ((subsetCommutant pentagonSet P).card : ℝ) * blochCoeff (pureStateDensity ψ) P ^ 2 =
          3 * blochCoeff (pureStateDensity ψ) P ^ 2 -
            (if P ∈ pentagonSet then 2 * blochCoeff (pureStateDensity ψ) P ^ 2 else 0) :=
      fun P hP ↦ by rw [hcomm P hP]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hpent_sub, ← Finset.mul_sum, ← bzInfo_apply]
  rw [pentagonSet_card, hsum_comm] at hform
  norm_num at hform
  linarith

/-- `pentagonSet` is a purity invariant with constant value `1`. -/
theorem isPurityInvariant_pentagonSet : IsPurityInvariant pentagonSet := by
  rw [isPurityInvariant_iff]
  exact ⟨1, fun _ hψ ↦ bzInfo_pentagonSet hψ⟩

/-! ### 5. Three-qubit 28 purity invariants (`App-SubsetsForN=3.tex`) -/

private def appHTable3List : List (PauliVec 3 × PauliVec 3) :=
  [ (![1, 0, 0], ![1, 1, 1]), (![1, 0, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 1]),
    (![0, 1, 0], ![1, 1, 1]), (![0, 1, 0], ![0, 1, 1]), (![1, 1, 0], ![0, 1, 1]),
    (![1, 0, 0], ![1, 1, 0]), (![1, 0, 0], ![1, 0, 0]), (![1, 1, 0], ![1, 0, 0]),
    (![0, 1, 0], ![1, 1, 0]), (![0, 1, 0], ![0, 1, 0]), (![1, 1, 0], ![0, 1, 0]),
    (![1, 0, 1], ![1, 1, 0]), (![1, 0, 1], ![1, 0, 0]), (![1, 1, 1], ![1, 0, 0]),
    (![0, 1, 1], ![1, 1, 0]), (![0, 1, 1], ![0, 1, 0]), (![1, 1, 1], ![0, 1, 0]),
    (![0, 0, 1], ![1, 1, 1]), (![0, 0, 1], ![0, 1, 1]), (![1, 0, 1], ![0, 1, 1]),
    (![0, 0, 1], ![1, 0, 1]), (![0, 0, 1], ![0, 0, 1]), (![1, 0, 1], ![0, 0, 1]),
    (![0, 1, 1], ![1, 0, 1]), (![0, 1, 1], ![0, 0, 1]), (![1, 1, 1], ![0, 0, 1]),
    (![1, 1, 1], ![1, 1, 1]) ]

private lemma appHTable3List_nodup : appHTable3List.Nodup := by decide

private lemma appHTable3List_valid :
    ∀ p ∈ appHTable3List, p.1 ⬝ᵥ p.2 = 1 := by decide

private lemma appHTable3List_mem_of_dot_eq_one :
    ∀ p : PauliVec 3 × PauliVec 3, p.1 ⬝ᵥ p.2 = 1 → p ∈ appHTable3List := by decide

/-- Explicit enumeration of the 28 defining pairs `(u, v)` (`g_Z^X = (0, u)`, `g_X^Z = (v, 0)`)
in rows 1–28 of `App-SubsetsForN=3.tex:1-155`. -/
def appHTable3 (k : Fin 28) : PurityPair 3 :=
  let p := appHTable3List.get (k.cast (by decide : 28 = appHTable3List.length))
  ⟨p.1, p.2, appHTable3List_valid p (List.get_mem _ _)⟩

/-- `appHTable3` is a bijection between `Fin 28` and `PurityPair 3`. -/
theorem appHTable3_bijective : Function.Bijective appHTable3 := by
  constructor
  · intro i j hij
    have hget : appHTable3List.get (i.cast (by decide : 28 = appHTable3List.length)) =
        appHTable3List.get (j.cast (by decide : 28 = appHTable3List.length)) :=
      Prod.ext (congrArg PurityPair.u hij) (congrArg PurityPair.v hij)
    have hidx := (List.nodup_iff_injective_get.mp appHTable3List_nodup) hget
    exact Fin.ext (Fin.val_eq_of_eq hidx)
  · intro ⟨u, v, huv⟩
    obtain ⟨m, hm⟩ := List.mem_iff_get.mp (appHTable3List_mem_of_dot_eq_one (u, v) huv)
    refine ⟨m.cast (by decide : appHTable3List.length = 28), ?_⟩
    have hu : (appHTable3 (m.cast (by decide : appHTable3List.length = 28))).u = u :=
      congrArg Prod.fst hm
    have hv : (appHTable3 (m.cast (by decide : appHTable3List.length = 28))).v = v :=
      congrArg Prod.snd hm
    cases hu; cases hv; rfl

/-- Total count of three-qubit dual-vector purity pairs: `Fintype.card (PurityPair 3) = 28`
(`App-SubsetsForN=3.tex:1-3`). -/
theorem card_purityPair_three : Fintype.card (PurityPair 3) = 28 :=
  (Fintype.card_of_bijective appHTable3_bijective).symm.trans (Fintype.card_fin 28)

private lemma eq_of_dot_eq_zero_iff {n : ℕ} (a b : PauliVec n)
    (h : ∀ x : PauliVec n, x ≠ 0 → (a ⬝ᵥ x = 0 ↔ b ⬝ᵥ x = 0)) : a = b := by
  ext i
  have hs : (Pi.single i (1 : ZMod 2) : PauliVec n) ≠ 0 := fun hs0 ↦ by
    have h1 := congrFun hs0 i
    simp at h1
  have hiff := h (Pi.single i (1 : ZMod 2)) hs
  simp only [dotProduct_single, mul_one] at hiff
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    simp_all

/-- Distinct `PurityPair n` parameters generate distinct `finsetJCircle` subsets. -/
theorem PurityPair.finsetJCircle_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun p : PurityPair n ↦ (p.toData hn).toGen.finsetJCircle) := by
  intro p q hpq
  dsimp only at hpq
  rw [finsetJCircle_toData_eq, finsetJCircle_toData_eq] at hpq
  have hu : p.u = q.u := eq_of_dot_eq_zero_iff p.u q.u fun x hx ↦ by
    have hx0 : (x, (0 : PauliVec n)) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
    have hp' : (x, (0 : PauliVec n)) ∈ pairFinsetJCircle p ↔ p.u ⬝ᵥ x = 0 := by
      simp [pairFinsetJCircle, hx0]
    have hq' : (x, (0 : PauliVec n)) ∈ pairFinsetJCircle q ↔ q.u ⬝ᵥ x = 0 := by
      simp [pairFinsetJCircle, hx0]
    exact hp'.symm.trans (by rw [hpq]; exact hq')
  have hv : p.v = q.v := eq_of_dot_eq_zero_iff p.v q.v fun z hz ↦ by
    have hz0 : ((0 : PauliVec n), z) ≠ 0 := fun h ↦ hz (congrArg Prod.snd h)
    have hp' : ((0 : PauliVec n), z) ∈ pairFinsetJCircle p ↔ p.v ⬝ᵥ z = 0 := by
      simp [pairFinsetJCircle, hz0]
    have hq' : ((0 : PauliVec n), z) ∈ pairFinsetJCircle q ↔ q.v ⬝ᵥ z = 0 := by
      simp [pairFinsetJCircle, hz0]
    exact hp'.symm.trans (by rw [hpq]; exact hq')
  cases p; cases q; cases hu; cases hv; rfl

/-- The 28 three-qubit subsets in `App-SubsetsForN=3.tex` are pairwise distinct. -/
theorem appHTable3_finsetJCircle_injective :
    Function.Injective (fun k : Fin 28 ↦ ((appHTable3 k).toData (by omega)).toGen.finsetJCircle) :=
  (PurityPair.finsetJCircle_injective (n := 3) (by omega)).comp appHTable3_bijective.injective

/-- Each of the 28 three-qubit subsets in `App-SubsetsForN=3.tex` has cardinality `27`. -/
theorem appHTable3_finsetJCircle_card (k : Fin 28) :
    ((appHTable3 k).toData (by omega)).toGen.finsetJCircle.card = 27 := by
  rw [finsetJCircle_toData_eq]
  have hall : ∀ p ∈ appHTable3List,
      ((Finset.univ.erase (0 : SympVec 3)).filter
        fun w ↦ w.1 ⬝ᵥ w.2 + p.1 ⬝ᵥ w.1 + p.2 ⬝ᵥ w.2 = 0).card = 27 := by decide
  exact hall _ (List.get_mem _ _)

/-- Explicit verification of Row 1 (`App-SubsetsForN=3.tex:14-16`) against its 27 listed Pauli
operators. -/
theorem appHTable3_row1_finsetJCircle :
    ((appHTable3 0).toData (by omega)).toGen.finsetJCircle =
      ({ (![0, 0, 1], ![0, 0, 0]), (![0, 0, 1], ![0, 0, 1]), (![0, 1, 0], ![0, 0, 0]),
         (![0, 1, 1], ![0, 0, 0]), (![0, 1, 1], ![0, 0, 1]), (![0, 1, 0], ![0, 1, 0]),
         (![0, 1, 1], ![0, 1, 0]), (![0, 1, 1], ![0, 1, 1]), (![0, 0, 0], ![0, 1, 1]),
         (![1, 0, 0], ![0, 0, 1]), (![1, 1, 0], ![0, 0, 1]), (![1, 1, 0], ![0, 1, 1]),
         (![1, 0, 0], ![0, 1, 0]), (![1, 0, 1], ![0, 1, 0]), (![1, 0, 1], ![0, 1, 1]),
         (![1, 0, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 0, 1]), (![1, 1, 0], ![1, 1, 1]),
         (![1, 0, 0], ![1, 1, 0]), (![1, 0, 1], ![1, 1, 0]), (![1, 0, 1], ![1, 1, 1]),
         (![0, 0, 0], ![1, 0, 1]), (![0, 1, 0], ![1, 0, 1]), (![0, 1, 0], ![1, 1, 1]),
         (![0, 0, 0], ![1, 1, 0]), (![0, 0, 1], ![1, 1, 0]),
         (![0, 0, 1], ![1, 1, 1]) } : Finset (SympVec 3)) := by
  rw [finsetJCircle_toData_eq]
  decide

end Papers.arxiv_2607_24987
