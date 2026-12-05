module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Reduced BCS Hamiltonian and Zero-Temperature BCS Functionals

Core definitions for the finite- and infinite-volume reduced BCS model in a three-dimensional
periodic box $\Lambda_L = [-L/2, L/2]^3$ at chemical potential $\mu > 1$ and pairing coupling
$g > 0$.

## Main declarations

* `Papers.arxiv_2609_04060.Momentum3`, `Papers.arxiv_2609_04060.latticePoint`,
  `Papers.arxiv_2609_04060.shellCont`, `Papers.arxiv_2609_04060.shellFinset`,
  `Papers.arxiv_2609_04060.fermiSeaFinset`: momentum space $\mathbb{R}^3$, dual lattice
  $\Lambda_L^* = \frac{2\pi}{L}\mathbb{Z}^3$, interacting shell $\Omega_\mu$, and finite-volume
  interacting shell $\Omega_{L,\mu}$.
* `Papers.arxiv_2609_04060.FockSpace`, `Papers.arxiv_2609_04060.annihilate`,
  `Papers.arxiv_2609_04060.create`, `Papers.arxiv_2609_04060.pairAnnihilate`,
  `Papers.arxiv_2609_04060.pairCreate`: fermionic Fock space
  $\mathcal{F}_f(L^2(\Lambda_L; \mathbb{C}^2))$ in the occupation-number basis with canonical
  annihilation, creation, and Cooper-pair operators.
* `Papers.arxiv_2609_04060.pairFieldZ`, `Papers.arxiv_2609_04060.interactionOp`,
  `Papers.arxiv_2609_04060.bcsQuadForm`, `Papers.arxiv_2609_04060.bcsHamTrunc`,
  `Papers.arxiv_2609_04060.groundStateEnergy`: the collective pair field $Z$, reduced BCS
  Hamiltonian $H_{L,\mu}$, and ground-state energy $E_0(L,\mu)$.
* `Papers.arxiv_2609_04060.fermiSeaEnergyFin`, `Papers.arxiv_2609_04060.fermiSeaEnergyDensity`,
  `Papers.arxiv_2609_04060.bcsFunctionalFin`, `Papers.arxiv_2609_04060.bcsScalarEnergyFin`,
  `Papers.arxiv_2609_04060.bcsMinEnergyFin`, `Papers.arxiv_2609_04060.bcsFunctionalAlphaInf`,
  `Papers.arxiv_2609_04060.bcsFunctionalInf`, `Papers.arxiv_2609_04060.bcsScalarEnergyInf`,
  `Papers.arxiv_2609_04060.bcsMinEnergyInf`: free Fermi-sea energies and finite- and
  infinite-volume BCS functionals.

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 1
(`eq:ReducedHam`, `eq:BCS-functional`, `eq:intro-shell-BCS`, `eq:BCS-scalar-finite-vol`,
`eq:thermodynamic-limit`) and Section 2 (`eq:finite-gamma-alpha`, `eq:infinite-gamma-alpha`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Core Type Abbreviations and Mode Ordering -/

/-- Three-dimensional Euclidean momentum space $\mathbb{R}^3$. -/
abbrev Momentum3 := EuclideanSpace ℝ (Fin 3)

/-- Single-particle mode index $(n, \sigma) \in \mathbb{Z}^3 \times \{\uparrow, \downarrow\}$,
with `true` denoting spin $\uparrow$ and `false` denoting spin $\downarrow$. -/
abbrev Mode := (Fin 3 → ℤ) × Bool

/-- Canonical linear ordering on single-particle modes `Mode` used to fix Slater-determinant
basis phases. -/
@[instance_reducible]
def instLinearOrderMode : LinearOrder Mode :=
  LinearOrder.lift' (fun i : Mode ↦ toLex (i.1 0, toLex (i.1 1, toLex (i.1 2, i.2)))) fun a b h ↦ by
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    rcases h with ⟨h0, h1, h2, hspin⟩
    ext i
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · exact hspin

/-- Fermionic Fock space $\mathcal{F}_f(L^2(\Lambda_L; \mathbb{C}^2))$ realized in the canonical
occupation-number Hilbert basis
$\ell^2(\mathrm{Finset}(\mathbb{Z}^3 \times \{\uparrow,\downarrow\}); \mathbb{C})$. -/
abbrev FockSpace := lp (fun _ : Finset Mode ↦ ℂ) 2

end Papers.arxiv_2609_04060

end
end

@[expose] public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Momentum Space, Dual Lattice, and Interacting Shells -/

/-- Embedding of an integer lattice index $n \in \mathbb{Z}^3$ into the dual momentum lattice
$\Lambda_L^* = \frac{2\pi}{L}\mathbb{Z}^3 \subset \mathbb{R}^3$. -/
def latticePoint (L : ℝ) (n : Fin 3 → ℤ) : Momentum3 :=
  (2 * Real.pi / L) • WithLp.toLp 2 (fun i : Fin 3 ↦ (n i : ℝ))

/-- Definitional equation for `latticePoint`. -/
lemma latticePoint_def (L : ℝ) (n : Fin 3 → ℤ) :
    latticePoint L n = (2 * Real.pi / L) • WithLp.toLp 2 (fun i : Fin 3 ↦ (n i : ℝ)) := rfl

/-- Squared Euclidean norm of `latticePoint L n`. -/
lemma norm_sq_latticePoint (L : ℝ) (n : Fin 3 → ℤ) :
    ‖latticePoint L n‖ ^ 2 = (2 * Real.pi / L) ^ 2 * ∑ i : Fin 3, ((n i : ℝ)) ^ 2 := by
  rw [latticePoint, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Negating the lattice index negates the momentum vector in $\Lambda_L^*$. -/
@[simp]
lemma latticePoint_neg (L : ℝ) (n : Fin 3 → ℤ) :
    latticePoint L (-n) = -latticePoint L n := by
  ext i
  simp [latticePoint]

/-- Squared Euclidean norm is invariant under momentum inversion $p \mapsto -p$. -/
lemma norm_sq_latticePoint_neg (L : ℝ) (n : Fin 3 → ℤ) :
    ‖latticePoint L (-n)‖ ^ 2 = ‖latticePoint L n‖ ^ 2 := by
  simp

/-- Continuous interacting momentum shell
$\Omega_\mu := \{p \in \mathbb{R}^3 : ||p|^2 - \mu| \le 1\}$. -/
def shellCont (μ : ℝ) : Set Momentum3 :=
  {p : Momentum3 | |‖p‖ ^ 2 - μ| ≤ 1}

/-- Definitional equation for `shellCont`. -/
lemma shellCont_def (μ : ℝ) : shellCont μ = {p : Momentum3 | |‖p‖ ^ 2 - μ| ≤ 1} := rfl

/-- Characterization of membership in `shellCont μ`. -/
@[simp]
lemma mem_shellCont_iff {μ : ℝ} {p : Momentum3} :
    p ∈ shellCont μ ↔ |‖p‖ ^ 2 - μ| ≤ 1 := Iff.rfl

/-- Coordinate bound for integer lattice points inside the ball $|p|^2 \le \mu + 1$. -/
def latticeBoxBound (L μ : ℝ) : ℤ :=
  (Nat.ceil (|L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1))) : ℤ) + 1

/-- Definitional equation for `latticeBoxBound`. -/
lemma latticeBoxBound_def (L μ : ℝ) :
    latticeBoxBound L μ = (Nat.ceil (|L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1))) : ℤ) + 1 :=
  rfl

/-- Finite integer cube $[-B, B]^3 \subset \mathbb{Z}^3$ enclosing all modes with
$|p|^2 \le \mu + 1$. -/
def latticeBox (L μ : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-latticeBoxBound L μ) (latticeBoxBound L μ))

/-- Definitional equation for `latticeBox`. -/
lemma latticeBox_def (L μ : ℝ) :
    latticeBox L μ =
      Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-latticeBoxBound L μ) (latticeBoxBound L μ)) :=
  rfl

/-- Every integer point with `‖latticePoint L n‖ ^ 2 ≤ μ + 1` lies in `latticeBox L μ`. -/
lemma mem_latticeBox_of_norm_sq_le {L μ : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ}
    (hn : ‖latticePoint L n‖ ^ 2 ≤ μ + 1) : n ∈ latticeBox L μ := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hsq : (2 * Real.pi / L) ^ 2 * ((n i : ℝ)) ^ 2 ≤ max 0 (μ + 1) := by
    have hsum : ((n i : ℝ)) ^ 2 ≤ ∑ j : Fin 3, ((n j : ℝ)) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
    have hc : 0 ≤ (2 * Real.pi / L) ^ 2 := sq_nonneg _
    calc
      (2 * Real.pi / L) ^ 2 * ((n i : ℝ)) ^ 2
        ≤ (2 * Real.pi / L) ^ 2 * ∑ j : Fin 3, ((n j : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsum hc
      _ = ‖latticePoint L n‖ ^ 2 := (norm_sq_latticePoint L n).symm
      _ ≤ μ + 1 := hn
      _ ≤ max 0 (μ + 1) := le_max_right _ _
  have habs : |(n i : ℝ)| ≤ |L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1)) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul : (2 * Real.pi / L * |(n i : ℝ)|) ^ 2 ≤ (Real.sqrt (max 0 (μ + 1))) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (le_max_left _ _)]
      exact hsq
    have hnonneg1 : 0 ≤ 2 * Real.pi / L * |(n i : ℝ)| := by positivity
    have hnonneg2 : 0 ≤ Real.sqrt (max 0 (μ + 1)) := Real.sqrt_nonneg _
    have hlin : 2 * Real.pi / L * |(n i : ℝ)| ≤ Real.sqrt (max 0 (μ + 1)) :=
      (sq_le_sq₀ hnonneg1 hnonneg2).mp hmul
    rw [abs_of_pos hL]
    calc
      |(n i : ℝ)| = (L / (2 * Real.pi)) * (2 * Real.pi / L * |(n i : ℝ)|) := by
        field_simp
      _ ≤ (L / (2 * Real.pi)) * Real.sqrt (max 0 (μ + 1)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
  have hceil : |(n i : ℝ)| < (latticeBoxBound L μ : ℝ) := by
    have h1 : |L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1)) ≤
        (Nat.ceil (|L| / (2 * Real.pi) * Real.sqrt (max 0 (μ + 1))) : ℝ) :=
      Nat.le_ceil _
    rw [latticeBoxBound, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith
  have hint : |n i| < latticeBoxBound L μ := by
    exact_mod_cast hceil
  exact ⟨by linarith [neg_abs_le (n i)], by linarith [le_abs_self (n i)]⟩

/-- Finite-volume interacting momentum shell $\Omega_{L,\mu} := \Lambda_L^* \cap \Omega_\mu$,
represented as the finite set of lattice indices $n \in \mathbb{Z}^3$ with
$||p_L(n)|^2 - \mu| \le 1$. -/
def shellFinset (L μ : ℝ) : Finset (Fin 3 → ℤ) :=
  (latticeBox L μ).filter (fun n ↦ |‖latticePoint L n‖ ^ 2 - μ| ≤ 1)

/-- Definitional equation for `shellFinset`. -/
lemma shellFinset_def (L μ : ℝ) :
    shellFinset L μ = (latticeBox L μ).filter (fun n ↦ |‖latticePoint L n‖ ^ 2 - μ| ≤ 1) := rfl

/-- Characterization of membership in `shellFinset L μ` for `0 < L`. -/
lemma mem_shellFinset_iff {L μ : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} :
    n ∈ shellFinset L μ ↔ |‖latticePoint L n‖ ^ 2 - μ| ≤ 1 := by
  simp only [shellFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_latticeBox_of_norm_sq_le hL (by linarith [le_abs_self (‖latticePoint L n‖ ^ 2 - μ)])

/-- Inversion symmetry $n \in \Omega_{L,\mu} \iff -n \in \Omega_{L,\mu}$. -/
lemma neg_mem_shellFinset_iff {L μ : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    -n ∈ shellFinset L μ ↔ n ∈ shellFinset L μ := by
  simp [mem_shellFinset_iff hL]

/-- For $\mu > 1$, the origin $p = 0$ lies strictly below the interacting shell $\Omega_{L,\mu}$. -/
lemma zero_notMem_shellFinset {L μ : ℝ} (hL : 0 < L) (hμ : 1 < μ) :
    (0 : Fin 3 → ℤ) ∉ shellFinset L μ := by
  rw [mem_shellFinset_iff hL]
  have hp0 : ‖latticePoint L 0‖ ^ 2 = 0 := by simp [norm_sq_latticePoint]
  rw [hp0, zero_sub, abs_neg, abs_of_pos (by linarith)]
  linarith

/-- Every mode $n \in \Omega_{L,\mu}$ satisfies $n \ne -n$ when $L > 0$ and $\mu > 1$. -/
lemma ne_neg_of_mem_shellFinset {L μ : ℝ} (hL : 0 < L) (hμ : 1 < μ) {n : Fin 3 → ℤ}
    (hn : n ∈ shellFinset L μ) : n ≠ -n := by
  intro heq
  have hn0 : n = 0 := by
    ext i
    have hi : n i = -n i := congrFun heq i
    have hzero : (0 : Fin 3 → ℤ) i = 0 := rfl
    omega
  rw [hn0] at hn
  exact zero_notMem_shellFinset hL hμ hn

/-- Finite-volume Fermi sea $\{n \in \mathbb{Z}^3 : |p_L(n)|^2 < \mu\}$. -/
def fermiSeaFinset (L μ : ℝ) : Finset (Fin 3 → ℤ) :=
  (latticeBox L μ).filter (fun n ↦ ‖latticePoint L n‖ ^ 2 < μ)

/-- Definitional equation for `fermiSeaFinset`. -/
lemma fermiSeaFinset_def (L μ : ℝ) :
    fermiSeaFinset L μ = (latticeBox L μ).filter (fun n ↦ ‖latticePoint L n‖ ^ 2 < μ) := rfl

/-- Characterization of membership in `fermiSeaFinset L μ` for `0 < L`. -/
lemma mem_fermiSeaFinset_iff {L μ : ℝ} (hL : 0 < L) {n : Fin 3 → ℤ} :
    n ∈ fermiSeaFinset L μ ↔ ‖latticePoint L n‖ ^ 2 < μ := by
  simp only [fermiSeaFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_latticeBox_of_norm_sq_le hL (by linarith)

/-- Single-particle kinetic energy relative to the chemical potential, $|p_L(n)|^2 - \mu$. -/
def modeEnergy (L μ : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  ‖latticePoint L n‖ ^ 2 - μ

/-- Definitional equation for `modeEnergy`. -/
lemma modeEnergy_def (L μ : ℝ) (n : Fin 3 → ℤ) :
    modeEnergy L μ n = ‖latticePoint L n‖ ^ 2 - μ := rfl

/-- Single-particle kinetic energy is even under $n \mapsto -n$. -/
@[simp]
lemma modeEnergy_neg (L μ : ℝ) (n : Fin 3 → ℤ) :
    modeEnergy L μ (-n) = modeEnergy L μ n := by
  simp [modeEnergy]

/-! ### Fermionic Fock Space Basis and Jordan--Wigner Sign -/

/-- Normalized Fock basis state $|S\rangle$ indexed by a finite occupied mode set $S$. -/
def fockBasisVec (S : Finset Mode) : FockSpace :=
  lp.single 2 S (1 : ℂ)

/-- Definitional equation for `fockBasisVec`. -/
lemma fockBasisVec_def (S : Finset Mode) : fockBasisVec S = lp.single 2 S (1 : ℂ) := rfl

/-- The Fock vacuum state $|\Omega\rangle = |\emptyset\rangle$. -/
def fockVacuum : FockSpace :=
  fockBasisVec ∅

/-- Definitional equation for `fockVacuum`. -/
lemma fockVacuum_def : fockVacuum = fockBasisVec ∅ := rfl

/-- Evaluation of a basis state at a mode set. -/
@[simp]
lemma fockBasisVec_apply (S T : Finset Mode) :
    (fockBasisVec S : Finset Mode → ℂ) T = if T = S then 1 else 0 := by
  simp [fockBasisVec, lp.single_apply, Pi.single_apply, eq_comm]

/-- Orthonormality of Fock basis vectors. -/
lemma inner_fockBasisVec (S T : Finset Mode) :
    inner ℂ (fockBasisVec S) (fockBasisVec T) = if S = T then 1 else 0 := by
  simp [fockBasisVec, lp.inner_single_left, Pi.single_apply]

/-- Every Fock basis vector has unit norm. -/
@[simp]
lemma norm_fockBasisVec (S : Finset Mode) : ‖fockBasisVec S‖ = 1 := by
  simp [fockBasisVec, lp.norm_single]

/-- The Fock vacuum has unit norm. -/
@[simp]
lemma norm_fockVacuum : ‖fockVacuum‖ = 1 :=
  norm_fockBasisVec ∅

/-- Jordan--Wigner fermionic sign $(-1)^{|\{j \in S : j < i\}|}$. -/
def fermionSign (i : Mode) (S : Finset Mode) : ℂ :=
  let _ := Classical.propDecidable
  (-1 : ℂ) ^ (S.filter (fun j ↦ @LT.lt Mode instLinearOrderMode.toLT j i)).card

/-- Definitional equation for `fermionSign`. -/
lemma fermionSign_def (i : Mode) (S : Finset Mode) :
    fermionSign i S =
      let _ := Classical.propDecidable
      (-1 : ℂ) ^ (S.filter (fun j ↦ @LT.lt Mode instLinearOrderMode.toLT j i)).card := rfl

@[simp]
lemma fermionSign_mul_self (i : Mode) (S : Finset Mode) :
    fermionSign i S * fermionSign i S = 1 := by
  dsimp [fermionSign]
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

@[simp]
lemma star_fermionSign (i : Mode) (S : Finset Mode) :
    star (fermionSign i S) = fermionSign i S := by
  simp [fermionSign]

@[simp]
lemma norm_fermionSign (i : Mode) (S : Finset Mode) :
    ‖fermionSign i S‖ = 1 := by
  simp [fermionSign]

end Papers.arxiv_2609_04060

end
end

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Bounded Annihilation and Truncated Kinetic Operators -/

/-- Equivalence between subsets omitting `i` and subsets containing `i`. -/
private def insertModeEquiv (i : Mode) :
    {S : Finset Mode // i ∉ S} ≃ {T : Finset Mode // i ∈ T} where
  toFun S := ⟨insert i S.1, Finset.mem_insert_self i S.1⟩
  invFun T := ⟨T.1.erase i, Finset.notMem_erase i T.1⟩
  left_inv S := Subtype.ext (Finset.erase_insert S.2)
  right_inv T := Subtype.ext (Finset.insert_erase T.2)

/-- Underlying linear map of the fermionic annihilation operator $a_i$ on `FockSpace`. -/
private def annihilateLinear (i : Mode) : FockSpace →ₗ[ℂ] FockSpace where
  toFun ψ :=
    ⟨fun S ↦ if i ∉ S then fermionSign i (insert i S) * ψ (insert i S) else 0, by
      classical
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsumm_all : Summable (fun S : Finset Mode ↦ ‖ψ S‖ ^ (2 : ℝ)) :=
        (lp.memℓp ψ).summable hp2
      have hsumm_in : Summable (fun T : {T : Finset Mode // i ∈ T} ↦ ‖ψ T.1‖ ^ (2 : ℝ)) :=
        hsumm_all.subtype _
      have hsumm_out :
          Summable (fun S : {S : Finset Mode // i ∉ S} ↦ ‖ψ (insert i S.1)‖ ^ (2 : ℝ)) :=
        (insertModeEquiv i).summable_iff.mpr hsumm_in
      have hsumm_ind :
          Summable (fun S : Finset Mode ↦
            ({S : Finset Mode | i ∉ S}.indicator (fun S ↦ ‖ψ (insert i S)‖ ^ (2 : ℝ))) S) :=
        (summable_subtype_iff_indicator
          (f := fun S : Finset Mode ↦ ‖ψ (insert i S)‖ ^ (2 : ℝ))
          (s := {S : Finset Mode | i ∉ S})).mp hsumm_out
      have hmem : Memℓp
          (fun S : Finset Mode ↦ if i ∉ S then fermionSign i (insert i S) * ψ (insert i S) else 0)
          2 := by
        rw [memℓp_gen_iff hp2]
        refine hsumm_ind.congr fun S ↦ ?_
        by_cases hi : i ∈ S <;> simp [Set.indicator, hi]
      exact hmem⟩
  map_add' ψ φ := by
    classical
    ext S
    simp only [lp.coeFn_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    classical
    ext S
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma norm_annihilateLinear_le (i : Mode) (ψ : FockSpace) :
    ‖annihilateLinear i ψ‖ ≤ 1 * ‖ψ‖ := by
  classical
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 : ‖annihilateLinear i ψ‖ ^ (2 : ℝ≥0∞).toReal =
      ∑' S : Finset Mode, ‖(annihilateLinear i ψ) S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 (annihilateLinear i ψ)
  have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' S : Finset Mode, ‖ψ S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  have hsumm : Summable (fun S : Finset Mode ↦ ‖ψ S‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ψ).summable hp2
  have hsub_sum : ∑' S : Finset Mode, ‖(annihilateLinear i ψ) S‖ ^ 2 =
      ∑' S : {S : Finset Mode // i ∉ S}, ‖ψ (insert i S.1)‖ ^ 2 := by
    have heq : (fun S : Finset Mode ↦ ‖(annihilateLinear i ψ) S‖ ^ 2) =
        {S : Finset Mode | i ∉ S}.indicator (fun S ↦ ‖ψ (insert i S)‖ ^ 2) := by
      ext S
      by_cases hi : i ∈ S <;> simp [annihilateLinear, Set.indicator, hi]
    rw [heq]
    exact (tsum_subtype {S : Finset Mode | i ∉ S} (fun S ↦ ‖ψ (insert i S)‖ ^ 2)).symm
  rw [hsub_sum]
  change ∑' S : {S : Finset Mode // i ∉ S}, ‖ψ ((insertModeEquiv i S).1)‖ ^ 2 ≤
    ∑' S : Finset Mode, ‖ψ S‖ ^ 2
  rw [(insertModeEquiv i).tsum_eq (fun T : {T : Finset Mode // i ∈ T} ↦ ‖ψ T.1‖ ^ 2)]
  exact (tsum_subtype {T : Finset Mode | i ∈ T} (fun T ↦ ‖ψ T‖ ^ 2)).trans_le
    (Summable.tsum_le_tsum
      (fun T ↦ by by_cases hT : i ∈ T <;> simp [Set.indicator, hT])
      ((summable_subtype_iff_indicator (f := fun T : Finset Mode ↦ ‖ψ T‖ ^ 2)
        (s := {T : Finset Mode | i ∈ T})).mp (hsumm.subtype _))
      hsumm)

/-- Bounded fermionic annihilation operator $a_i : \mathcal{F}_f \to_L[\mathbb{C}] \mathcal{F}_f$
for mode $i = (n, \sigma)$. -/
def annihilate (i : Mode) : FockSpace →L[ℂ] FockSpace :=
  (annihilateLinear i).mkContinuous 1 (norm_annihilateLinear_le i)

/-- Coordinate action of `annihilate i`. -/
@[simp]
lemma annihilate_apply (i : Mode) (ψ : FockSpace) (S : Finset Mode) :
    (annihilate i ψ) S =
      @ite _ (i ∉ S) (Classical.propDecidable _)
        (fermionSign i (insert i S) * ψ (insert i S)) 0 := by
  classical
  change (annihilateLinear i ψ) S = _
  simp [annihilateLinear]

/-- Operator norm of `annihilate i` is at most `1`. -/
lemma norm_annihilate_le (i : Mode) : ‖annihilate i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Bounded momentum-cutoff kinetic operator $T_{\le M}$ acting diagonally on Fock basis vectors
by summing $(|p_L(n)|^2 - \mu)$ over occupied modes in `latticeBox L M` with $|p_L(n)|^2 \le M$. -/
private def kineticTruncLinear (L μ M : ℝ) : FockSpace →ₗ[ℂ] FockSpace where
  toFun ψ :=
    ⟨fun S ↦
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
          modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S, by
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let B : Finset Mode := (latticeBox L M) ×ˢ (Finset.univ : Finset Bool)
      let C : ℝ := (∑ i ∈ B, |modeEnergy L μ i.1|) ^ 2 + 1
      have hbound : ∀ S : Finset Mode,
          ‖((∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
              modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S‖ ^ (2 : ℝ) ≤
            C * ‖ψ S‖ ^ (2 : ℝ) := by
        intro S
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.norm_real,
          Real.norm_eq_abs, Real.rpow_two, Real.rpow_two]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub :
            S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M) ⊆ B := by
          intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_product.mpr ⟨hi.2.1, Finset.mem_univ _⟩
        have habs :
            |∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
              modeEnergy L μ i.1| ≤ ∑ i ∈ B, |modeEnergy L μ i.1| := by
          calc
            |∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
                modeEnergy L μ i.1|
              ≤ ∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
                  |modeEnergy L μ i.1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ B, |modeEnergy L μ i.1| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)
        have hsq := sq_le_sq₀ (abs_nonneg _)
          (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) |>.mpr habs
        linarith
      have hmem : Memℓp
          (fun S : Finset Mode ↦
            ((∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
                modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S) 2 := by
        rw [memℓp_gen_iff hp2]
        exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
          (((lp.memℓp ψ).summable hp2).mul_left C)
      exact hmem⟩
  map_add' ψ φ := by
    ext S
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext S
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma norm_kineticTruncLinear_le (L μ M : ℝ) (ψ : FockSpace) :
    ‖kineticTruncLinear L μ M ψ‖ ≤
      (∑ i ∈ (latticeBox L M) ×ˢ (Finset.univ : Finset Bool), |modeEnergy L μ i.1| + 1) * ‖ψ‖ := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let B : Finset Mode := (latticeBox L M) ×ˢ (Finset.univ : Finset Bool)
  let C : ℝ := ∑ i ∈ B, |modeEnergy L μ i.1| + 1
  have hC : 0 ≤ C := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow]
  have h1 : ‖kineticTruncLinear L μ M ψ‖ ^ (2 : ℝ≥0∞).toReal =
      ∑' S : Finset Mode, ‖(kineticTruncLinear L μ M ψ) S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 (kineticTruncLinear L μ M ψ)
  have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' S : Finset Mode, ‖ψ S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun S ↦ ?_)
    (((lp.memℓp (kineticTruncLinear L μ M ψ)).summable hp2).congr
      (fun S ↦ by simp [ENNReal.toReal_ofNat]))
    ((((lp.memℓp ψ).summable hp2).congr
      (fun S ↦ by simp [ENNReal.toReal_ofNat])).mul_left _)
  simp only [kineticTruncLinear, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsub : S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M) ⊆ B := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_product.mpr ⟨hi.2.1, Finset.mem_univ _⟩
  have habs :
      |∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
        modeEnergy L μ i.1| ≤ C := by
    calc
      |∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
          modeEnergy L μ i.1|
        ≤ ∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
            |modeEnergy L μ i.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ B, |modeEnergy L μ i.1| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ C := by simp [C]
  exact (sq_le_sq₀ (abs_nonneg _) hC).mpr habs

/-- Bounded momentum-cutoff kinetic operator
$T_{\le M} : \mathcal{F}_f \to_L[\mathbb{C}] \mathcal{F}_f$. -/
def kineticTrunc (L μ M : ℝ) : FockSpace →L[ℂ] FockSpace :=
  (kineticTruncLinear L μ M).mkContinuous
    (∑ i ∈ (latticeBox L M) ×ˢ (Finset.univ : Finset Bool), |modeEnergy L μ i.1| + 1)
    (norm_kineticTruncLinear_le L μ M)

/-- Coordinate action of `kineticTrunc L μ M`. -/
@[simp]
lemma kineticTrunc_apply (L μ M : ℝ) (ψ : FockSpace) (S : Finset Mode) :
    (kineticTrunc L μ M ψ) S =
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
          modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S := by
  change (kineticTruncLinear L μ M ψ) S = _
  rfl

end Papers.arxiv_2609_04060

end
end

@[expose] public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Creation, Number, and Cooper-Pair Operators -/

/-- Bounded fermionic creation operator $a_i^* := a_i^\dagger$ on $\mathcal{F}_f$. -/
def create (i : Mode) : FockSpace →L[ℂ] FockSpace :=
  (annihilate i).adjoint

/-- Definitional equation for `create`. -/
lemma create_def (i : Mode) : create i = (annihilate i).adjoint := rfl

/-- Adjoint of `create i` is `annihilate i`. -/
@[simp]
lemma create_adjoint (i : Mode) : (create i).adjoint = annihilate i :=
  ContinuousLinearMap.adjoint_adjoint (annihilate i)

/-- Operator norm of `create i` is at most `1`. -/
lemma norm_create_le (i : Mode) : ‖create i‖ ≤ 1 := by
  rw [create, LinearIsometryEquiv.norm_map]
  exact norm_annihilate_le i

/-- Mode occupation number operator $n_i := a_i^* a_i$. -/
def numOp (i : Mode) : FockSpace →L[ℂ] FockSpace :=
  create i ∘L annihilate i

/-- Definitional equation for `numOp`. -/
lemma numOp_def (i : Mode) : numOp i = create i ∘L annihilate i := rfl

/-- Cooper-pair annihilation operator $b_p := a_{-p,\downarrow} a_{p,\uparrow}$ at lattice index
$n \in \mathbb{Z}^3$. -/
def pairAnnihilate (n : Fin 3 → ℤ) : FockSpace →L[ℂ] FockSpace :=
  annihilate (-n, false) ∘L annihilate (n, true)

/-- Definitional equation for `pairAnnihilate`. -/
lemma pairAnnihilate_def (n : Fin 3 → ℤ) :
    pairAnnihilate n = annihilate (-n, false) ∘L annihilate (n, true) := rfl

/-- Cooper-pair creation operator $b_p^* := b_p^\dagger = a_{p,\uparrow}^* a_{-p,\downarrow}^*$
at lattice index $n \in \mathbb{Z}^3$. -/
def pairCreate (n : Fin 3 → ℤ) : FockSpace →L[ℂ] FockSpace :=
  (pairAnnihilate n).adjoint

/-- Definitional equation for `pairCreate`. -/
lemma pairCreate_def (n : Fin 3 → ℤ) : pairCreate n = (pairAnnihilate n).adjoint := rfl

/-- Adjoint of `pairCreate n` is `pairAnnihilate n`. -/
@[simp]
lemma pairCreate_adjoint (n : Fin 3 → ℤ) : (pairCreate n).adjoint = pairAnnihilate n :=
  ContinuousLinearMap.adjoint_adjoint (pairAnnihilate n)

/-- Product factorization $b_p^* = a_{p,\uparrow}^* a_{-p,\downarrow}^*$. -/
lemma pairCreate_eq_comp (n : Fin 3 → ℤ) :
    pairCreate n = create (n, true) ∘L create (-n, false) := by
  rw [pairCreate, pairAnnihilate, ContinuousLinearMap.adjoint_comp, create, create]

/-! ### Reduced BCS Hamiltonian, Collective Pair Field, and Ground-State Energy -/

/-- Basis-state kinetic energy $\sum_{(n,\sigma) \in S} (|p_L(n)|^2 - \mu)$. -/
def basisKineticEnergy (L μ : ℝ) (S : Finset Mode) : ℝ :=
  ∑ i ∈ S, modeEnergy L μ i.1

/-- Definitional equation for `basisKineticEnergy`. -/
lemma basisKineticEnergy_def (L μ : ℝ) (S : Finset Mode) :
    basisKineticEnergy L μ S = ∑ i ∈ S, modeEnergy L μ i.1 := rfl

/-- Quadratic form domain of the kinetic energy on $\mathcal{F}_f$. -/
def InFormDomain (L μ : ℝ) (ψ : FockSpace) : Prop :=
  Summable (fun S : Finset Mode ↦ |basisKineticEnergy L μ S| * ‖ψ S‖ ^ 2)

/-- Definitional equation for `InFormDomain`. -/
lemma inFormDomain_def (L μ : ℝ) (ψ : FockSpace) :
    InFormDomain L μ ψ = Summable (fun S : Finset Mode ↦ |basisKineticEnergy L μ S| * ‖ψ S‖ ^ 2) :=
  rfl

/-- The Fock vacuum lies in `InFormDomain L μ`. -/
lemma inFormDomain_fockVacuum (L μ : ℝ) : InFormDomain L μ fockVacuum := by
  refine summable_of_ne_finset_zero (s := {∅}) fun S hS ↦ ?_
  have hne : S ≠ ∅ := by simpa using hS
  simp [fockVacuum, hne]

/-- Expectation value of the kinetic energy $\langle \psi, T \psi \rangle$ on the quadratic form
domain. -/
def kineticForm (L μ : ℝ) (ψ : FockSpace) : ℝ :=
  ∑' S : Finset Mode, basisKineticEnergy L μ S * ‖ψ S‖ ^ 2

/-- Definitional equation for `kineticForm`. -/
lemma kineticForm_def (L μ : ℝ) (ψ : FockSpace) :
    kineticForm L μ ψ = ∑' S : Finset Mode, basisKineticEnergy L μ S * ‖ψ S‖ ^ 2 := rfl

@[simp]
lemma kineticForm_fockVacuum (L μ : ℝ) : kineticForm L μ fockVacuum = 0 := by
  rw [kineticForm, tsum_eq_single ∅]
  · simp [basisKineticEnergy]
  · intro S hS
    simp [fockVacuum, hS]

/-- Collective pair field $Z := \frac{g}{\sqrt{\mu}L^3} \sum_{p \in \Omega_{L,\mu}} b_p$. -/
def pairFieldZ (L μ g : ℝ) : FockSpace →L[ℂ] FockSpace :=
  ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) • ∑ n ∈ shellFinset L μ, pairAnnihilate n

/-- Definitional equation for `pairFieldZ`. -/
lemma pairFieldZ_def (L μ g : ℝ) :
    pairFieldZ L μ g =
      ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) • ∑ n ∈ shellFinset L μ, pairAnnihilate n := rfl

/-- Attractive BCS pairing interaction $W := -\frac{\sqrt{\mu}L^3}{g} Z^* Z$. -/
def interactionOp (L μ g : ℝ) : FockSpace →L[ℂ] FockSpace :=
  -(((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) • ((pairFieldZ L μ g).adjoint ∘L pairFieldZ L μ g))

/-- Definitional equation for `interactionOp`. -/
lemma interactionOp_def (L μ g : ℝ) :
    interactionOp L μ g =
      -(((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) • ((pairFieldZ L μ g).adjoint ∘L pairFieldZ L μ g)) :=
  rfl

/-- Quadratic form $\langle \psi, H_{L,\mu} \psi \rangle$ of the reduced BCS Hamiltonian on
$\mathcal{F}_f$. -/
def bcsQuadForm (L μ g : ℝ) (ψ : FockSpace) : ℝ :=
  kineticForm L μ ψ + RCLike.re (inner ℂ ψ (interactionOp L μ g ψ))

/-- Definitional equation for `bcsQuadForm`. -/
lemma bcsQuadForm_def (L μ g : ℝ) (ψ : FockSpace) :
    bcsQuadForm L μ g ψ = kineticForm L μ ψ + RCLike.re (inner ℂ ψ (interactionOp L μ g ψ)) := rfl

/-- Bounded momentum-cutoff reduced BCS Hamiltonian $H_{L,\mu}^{(M)} := T_{\le M} + W$. -/
def bcsHamTrunc (L μ g M : ℝ) : FockSpace →L[ℂ] FockSpace :=
  kineticTrunc L μ M + interactionOp L μ g

/-- Definitional equation for `bcsHamTrunc`. -/
lemma bcsHamTrunc_def (L μ g M : ℝ) :
    bcsHamTrunc L μ g M = kineticTrunc L μ M + interactionOp L μ g := rfl

/-- Finite-volume ground-state energy $E_0(L,\mu) := \inf_{\psi \in \mathcal{D}(Q) \setminus \{0\}}
\frac{\langle \psi, H_{L,\mu} \psi \rangle}{\|\psi\|^2}$ on the full fermionic Fock space. -/
def groundStateEnergy (L μ g : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ψ : FockSpace, ψ ≠ 0 ∧ InFormDomain L μ ψ ∧
    E = bcsQuadForm L μ g ψ / ‖ψ‖ ^ 2}

/-- Definitional equation for `groundStateEnergy`. -/
lemma groundStateEnergy_def (L μ g : ℝ) :
    groundStateEnergy L μ g =
      sInf {E : ℝ | ∃ ψ : FockSpace, ψ ≠ 0 ∧ InFormDomain L μ ψ ∧
        E = bcsQuadForm L μ g ψ / ‖ψ‖ ^ 2} := rfl

/-! ### Free Fermi Sea and Finite- and Infinite-Volume BCS Functionals -/

/-- Finite-volume free Fermi sea energy
$E_{\mathrm{FS}}(L,\mu) := 2 \sum_{p \in \Lambda_L^* : |p|^2 < \mu} (|p|^2 - \mu)$. -/
def fermiSeaEnergyFin (L μ : ℝ) : ℝ :=
  2 * ∑ n ∈ fermiSeaFinset L μ, modeEnergy L μ n

/-- Definitional equation for `fermiSeaEnergyFin`. -/
lemma fermiSeaEnergyFin_def (L μ : ℝ) :
    fermiSeaEnergyFin L μ = 2 * ∑ n ∈ fermiSeaFinset L μ, modeEnergy L μ n := rfl

/-- Infinite-volume free Fermi sea energy density
$e_{\mathrm{FS}}(\mu) := 2 \int_{\{|p|^2 < \mu\}} (|p|^2 - \mu)\,\frac{dp}{(2\pi)^3}$. -/
def fermiSeaEnergyDensity (μ : ℝ) : ℝ :=
  2 * ∫ p in {p : Momentum3 | ‖p‖ ^ 2 < μ}, (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3

/-- Definitional equation for `fermiSeaEnergyDensity`. -/
lemma fermiSeaEnergyDensity_def (μ : ℝ) :
    fermiSeaEnergyDensity μ =
      2 * ∫ p in {p : Momentum3 | ‖p‖ ^ 2 < μ}, (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 := rfl

/-- Admissibility condition for finite-volume density pairs $(\gamma, \alpha)$ on $\Omega_{L,\mu}$:
$\gamma_p \in [0, 1]$ and $|\alpha_p|^2 = \gamma_p(1 - \gamma_p)$. -/
def IsAdmissibleDensityFin (L μ : ℝ) (γ : (Fin 3 → ℤ) → ℝ) (α : (Fin 3 → ℤ) → ℂ) : Prop :=
  ∀ n ∈ shellFinset L μ, γ n ∈ Set.Icc (0 : ℝ) 1 ∧ ‖α n‖ ^ 2 = γ n * (1 - γ n)

/-- Definitional equation for `IsAdmissibleDensityFin`. -/
lemma isAdmissibleDensityFin_def (L μ : ℝ) (γ : (Fin 3 → ℤ) → ℝ) (α : (Fin 3 → ℤ) → ℂ) :
    IsAdmissibleDensityFin L μ γ α =
      (∀ n ∈ shellFinset L μ, γ n ∈ Set.Icc (0 : ℝ) 1 ∧ ‖α n‖ ^ 2 = γ n * (1 - γ n)) := rfl

/-- Finite-volume $(\gamma, \alpha)$ BCS energy functional
$\mathscr{F}^{\mathrm{BCS}}_{L,\mu}[\gamma, \alpha]$ after subtracting $E_{\mathrm{FS}}(L,\mu)$. -/
def bcsFunctionalFin (L μ g : ℝ) (γ : (Fin 3 → ℤ) → ℝ) (α : (Fin 3 → ℤ) → ℂ) : ℝ :=
  2 * ∑ n ∈ shellFinset L μ,
    modeEnergy L μ n * (γ n - if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) -
    (g / (Real.sqrt μ * L ^ 3)) * ‖∑ n ∈ shellFinset L μ, α n‖ ^ 2

/-- Definitional equation for `bcsFunctionalFin`. -/
lemma bcsFunctionalFin_def (L μ g : ℝ) (γ : (Fin 3 → ℤ) → ℝ) (α : (Fin 3 → ℤ) → ℂ) :
    bcsFunctionalFin L μ g γ α =
      2 * ∑ n ∈ shellFinset L μ,
        modeEnergy L μ n * (γ n - if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) -
        (g / (Real.sqrt μ * L ^ 3)) * ‖∑ n ∈ shellFinset L μ, α n‖ ^ 2 := rfl

/-- Finite-volume scalar BCS energy $\mathscr{E}^{\mathrm{BCS}}_{L,\mu}(\Delta)$. -/
def bcsScalarEnergyFin (L μ g : ℝ) (Δ : ℂ) : ℝ :=
  (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 +
    ∑ n ∈ shellFinset L μ,
      (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ‖ ^ 2))

/-- Definitional equation for `bcsScalarEnergyFin`. -/
lemma bcsScalarEnergyFin_def (L μ g : ℝ) (Δ : ℂ) :
    bcsScalarEnergyFin L μ g Δ =
      (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 +
        ∑ n ∈ shellFinset L μ,
          (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ‖ ^ 2)) := rfl

/-- Minimum $E^{\mathrm{BCS}}_{L,\mu} := \inf_{\Delta \in \mathbb{C}}
\mathscr{E}^{\mathrm{BCS}}_{L,\mu}(\Delta)$ of the finite-volume scalar BCS functional. -/
def bcsMinEnergyFin (L μ g : ℝ) : ℝ :=
  sInf (Set.range (bcsScalarEnergyFin L μ g))

/-- Definitional equation for `bcsMinEnergyFin`. -/
lemma bcsMinEnergyFin_def (L μ g : ℝ) :
    bcsMinEnergyFin L μ g = sInf (Set.range (bcsScalarEnergyFin L μ g)) := rfl

/-- Admissibility condition for infinite-volume pairing functions
$\alpha : \mathbb{R}^3 \to \mathbb{C}$: measurable, bounded by $\frac{1}{2}$, and in the
kinetic-energy domain of $\mathcal{F}^{\mathrm{BCS}}_\mu$. -/
def IsAdmissibleAlphaInf (μ : ℝ) (α : Momentum3 → ℂ) : Prop :=
  Measurable α ∧ (∀ p : Momentum3, ‖α p‖ ≤ 1 / 2) ∧
    MeasureTheory.Integrable (fun p : Momentum3 ↦
      |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)

/-- Definitional equation for `IsAdmissibleAlphaInf`. -/
lemma isAdmissibleAlphaInf_def (μ : ℝ) (α : Momentum3 → ℂ) :
    IsAdmissibleAlphaInf μ α =
      (Measurable α ∧ (∀ p : Momentum3, ‖α p‖ ≤ 1 / 2) ∧
        MeasureTheory.Integrable (fun p : Momentum3 ↦
          |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)) := rfl

/-- Infinite-volume pure-$\alpha$ zero-temperature BCS functional
$\mathcal{F}^{\mathrm{BCS}}_\mu[\alpha]$. -/
def bcsFunctionalAlphaInf (μ g : ℝ) (α : Momentum3 → ℂ) : ℝ :=
  (∫ p : Momentum3,
    |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) -
    (g / Real.sqrt μ) * ‖∫ p in shellCont μ, α p * (2 * Real.pi)⁻¹ ^ 3‖ ^ 2

/-- Definitional equation for `bcsFunctionalAlphaInf`. -/
lemma bcsFunctionalAlphaInf_def (μ g : ℝ) (α : Momentum3 → ℂ) :
    bcsFunctionalAlphaInf μ g α =
      (∫ p : Momentum3,
        |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) -
        (g / Real.sqrt μ) * ‖∫ p in shellCont μ, α p * (2 * Real.pi)⁻¹ ^ 3‖ ^ 2 := rfl

/-- Admissibility condition for infinite-volume density pairs $(\gamma, \alpha)$ on $\Omega_\mu$. -/
def IsAdmissibleDensityInf (μ : ℝ) (γ : Momentum3 → ℝ) (α : Momentum3 → ℂ) : Prop :=
  Measurable γ ∧ Measurable α ∧ (∀ p ∈ shellCont μ, γ p ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)), ‖α p‖ ^ 2 = γ p * (1 - γ p))

/-- Definitional equation for `IsAdmissibleDensityInf`. -/
lemma isAdmissibleDensityInf_def (μ : ℝ) (γ : Momentum3 → ℝ) (α : Momentum3 → ℂ) :
    IsAdmissibleDensityInf μ γ α =
      (Measurable γ ∧ Measurable α ∧ (∀ p ∈ shellCont μ, γ p ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)), ‖α p‖ ^ 2 = γ p * (1 - γ p))) := rfl

/-- Infinite-volume $(\gamma, \alpha)$ BCS energy functional
$\mathscr{F}^{\mathrm{BCS}}_\mu[\gamma, \alpha]$. -/
def bcsFunctionalInf (μ g : ℝ) (γ : Momentum3 → ℝ) (α : Momentum3 → ℂ) : ℝ :=
  2 * (∫ p in shellCont μ,
    (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) -
    (g / Real.sqrt μ) * ‖∫ p in shellCont μ, α p * (2 * Real.pi)⁻¹ ^ 3‖ ^ 2

/-- Definitional equation for `bcsFunctionalInf`. -/
lemma bcsFunctionalInf_def (μ g : ℝ) (γ : Momentum3 → ℝ) (α : Momentum3 → ℂ) :
    bcsFunctionalInf μ g γ α =
      2 * (∫ p in shellCont μ,
        (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) -
        (g / Real.sqrt μ) * ‖∫ p in shellCont μ, α p * (2 * Real.pi)⁻¹ ^ 3‖ ^ 2 := rfl

/-- Infinite-volume scalar BCS energy $\mathscr{E}^{\mathrm{BCS}}_\mu(\Delta)$. -/
def bcsScalarEnergyInf (μ g : ℝ) (Δ : ℂ) : ℝ :=
  (Real.sqrt μ / g) * ‖Δ‖ ^ 2 +
    ∫ p in shellCont μ,
      (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3

/-- Definitional equation for `bcsScalarEnergyInf`. -/
lemma bcsScalarEnergyInf_def (μ g : ℝ) (Δ : ℂ) :
    bcsScalarEnergyInf μ g Δ =
      (Real.sqrt μ / g) * ‖Δ‖ ^ 2 +
        ∫ p in shellCont μ,
          (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := rfl

/-- Minimum $e_{\mathrm{BCS}}(\mu) := \inf_{\Delta \in \mathbb{C}}
\mathscr{E}^{\mathrm{BCS}}_\mu(\Delta)$ of the infinite-volume scalar BCS functional. -/
def bcsMinEnergyInf (μ g : ℝ) : ℝ :=
  sInf (Set.range (bcsScalarEnergyInf μ g))

/-- Definitional equation for `bcsMinEnergyInf`. -/
lemma bcsMinEnergyInf_def (μ g : ℝ) :
    bcsMinEnergyInf μ g = sInf (Set.range (bcsScalarEnergyInf μ g)) := rfl

end Papers.arxiv_2609_04060
