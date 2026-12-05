module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2606_08215.CliffordQuotient
public import Papers.arxiv_2606_08215.SymplecticMaps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Right Splitting of the Single-Qubit Clifford Group

Formalizes Section 6, Proposition 6.1 (`\label{two}`) of `arXiv:2606.08215v1`: both
`cliffordExtension ![2]` and `projCliffordExtension ![2]` split on the right via an explicit
homomorphism $\vartheta : \mathrm{SL}(2, \mathbb{Z}_2) \to^* \mathcal{C}_2$ (standard Lean axioms
only).

## Main declarations

* `Papers.«arxiv-2606.08215».multiTwoEquivFinTwo`, `qubitS`, `qubitT`: reindexing and explicit
  unitary generators $S, T \in \mathcal{C}_2$.
* `Papers.«arxiv-2606.08215».qubitSL2Hom`: homomorphism
  $\mathrm{SL}(2, \mathbb{Z}_2) \to^* \mathcal{C}_2$ sending $s \mapsto S$, $t \mapsto T$.
* `Papers.«arxiv-2606.08215».qubitCliffordSplitting`, `qubitProjCliffordSplitting`: right
  splittings for `cliffordExtension ![2]` and `projCliffordExtension ![2]` (Proposition 6.1).

## Source correspondence

* `arXiv:2606.08215v1`, Section 6 (lines 1050–1071): Proposition 6.1 (`\label{two}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-! ### Reindexing between `Fin 2` and `MultiIdx ![2]` -/

/-- Canonical bijection between `MultiIdx ![2]` and `Fin 2`. -/
def multiTwoEquivFinTwo : MultiIdx ![2] ≃ Fin 2 where
  toFun x := x 0
  invFun j i := Fin.cast (by fin_cases i; rfl) j
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Forward evaluation of `multiTwoEquivFinTwo`. -/
@[simp] theorem multiTwoEquivFinTwo_apply (x : MultiIdx ![2]) :
    multiTwoEquivFinTwo x = x 0 := by rfl

/-- Inverse evaluation of `multiTwoEquivFinTwo` at coordinate `0`. -/
@[simp] theorem multiTwoEquivFinTwo_symm_apply (j : Fin 2) :
    multiTwoEquivFinTwo.symm j 0 = j := by rfl

private lemma reindex_two_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm (A * B) =
      Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm A *
        Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm B := by
  ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.mul_apply]; exact (Fintype.sum_equiv multiTwoEquivFinTwo _ _ fun _ ↦ rfl).symm
private lemma reindex_two_one :
    Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]
private lemma reindex_two_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm A)ᴴ =
      Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm Aᴴ := by ext _ _; rfl
private def reindexTwoUnitary :
    Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (MultiIdx ![2]) ℂ where
  toFun U := ⟨Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm U.1, by
    have hu : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, reindex_two_conjTranspose,
      ← reindex_two_mul, hu, reindex_two_one]⟩
  map_one' := Subtype.ext reindex_two_one
  map_mul' _ _ := Subtype.ext (reindex_two_mul _ _)
@[simp] private lemma reindexTwoUnitary_val (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (reindexTwoUnitary U).1 =
      Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm U.1 := rfl
private lemma reindexTwoUnitary_scalarUnit (z : unitary ℂ) :
    reindexTwoUnitary (scalarUnit (Fin 2) z) = scalarUnit (MultiIdx ![2]) z :=
  Subtype.ext <| by
    ext x y; simp only [reindexTwoUnitary_val, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, scalarUnit_val, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Equiv.apply_eq_iff_eq]
private lemma reindexTwoUnitary_weyl (a b : ℤ) :
    reindexTwoUnitary (pauliP 2 ^ a * pauliQ 2 ^ b) = weylOp ![2] ![a] ![b] := by
  apply Subtype.ext; ext x y
  simp only [reindexTwoUnitary_val, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    multiTwoEquivFinTwo_apply, weylOp_def, kronUnit_val, kronProd_apply, Fin.prod_univ_one]; rfl

/-! ### Explicit generators $S, T \in \mathcal{C}_2$ and their $S_3$ and Weyl relations -/

/-- Explicit $2 \times 2$ matrix $S_0 = \frac{\sqrt{2}}{2} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
noncomputable def qubitS0Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![1, -1]]

/-- Unfolding formula for `qubitS0Mat`. -/
theorem qubitS0Mat_def :
    qubitS0Mat = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![1, -1]] := by rfl

/-- Explicit $2 \times 2$ matrix $T_0 = \frac{\sqrt{2}}{2} \begin{pmatrix} -1 & -i \\ i & 1
\end{pmatrix}$. -/
noncomputable def qubitT0Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • Matrix.of ![![-1, -Complex.I], ![Complex.I, 1]]

/-- Unfolding formula for `qubitT0Mat`. -/
theorem qubitT0Mat_def : qubitT0Mat =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • Matrix.of ![![-1, -Complex.I], ![Complex.I, 1]] := by rfl

private lemma smul_sqrt2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) • A) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) • B) =
      (1 / 2 : ℂ) • (A * B) := by
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num]; push_cast; rfl
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
private lemma smul_sqrt2_conj (A M B : Matrix (Fin 2) (Fin 2) ℂ) :
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) • A) * M * (((Real.sqrt 2 / 2 : ℝ) : ℂ) • B) =
      (1 / 2 : ℂ) • (A * M * B) := by
  rw [mul_assoc, mul_smul_comm, smul_sqrt2_mul, ← mul_assoc]
private lemma qubitS0Mat_mul_self : qubitS0Mat * qubitS0Mat = 1 := by
  rw [qubitS0Mat_def, smul_sqrt2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
private lemma qubitT0Mat_mul_self : qubitT0Mat * qubitT0Mat = 1 := by
  rw [qubitT0Mat_def, smul_sqrt2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
private lemma qubitS0Mat_mul_qubitT0Mat_pow_three : (qubitS0Mat * qubitT0Mat) ^ 3 = 1 := by
  have hst : qubitS0Mat * qubitT0Mat = (1 / 2 : ℂ) •
      Matrix.of ![![-1 + Complex.I, -Complex.I + 1], ![-1 - Complex.I, -Complex.I - 1]] := by
    rw [qubitS0Mat_def, qubitT0Mat_def, smul_sqrt2_mul]; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [pow_three, hst]; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp <;> ring

private lemma mem_unitary_of_herm_sq {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : Mᴴ = M) (hsq : M * M = 1) : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hh]; exact hsq

/-- Unitarity of `qubitS0Mat`. -/
theorem qubitS0Mat_mem_unitaryGroup : qubitS0Mat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitary_of_herm_sq (by
    ext i j; rw [Matrix.conjTranspose_apply, qubitS0Mat_def]; fin_cases i <;> fin_cases j <;> simp)
    qubitS0Mat_mul_self

/-- Unitarity of `qubitT0Mat`. -/
theorem qubitT0Mat_mem_unitaryGroup : qubitT0Mat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitary_of_herm_sq (by
    ext i j; rw [Matrix.conjTranspose_apply, qubitT0Mat_def]; fin_cases i <;> fin_cases j <;> simp)
    qubitT0Mat_mul_self

private noncomputable def qubitS0 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitS0Mat, qubitS0Mat_mem_unitaryGroup⟩
private noncomputable def qubitT0 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨qubitT0Mat, qubitT0Mat_mem_unitaryGroup⟩

/-- Explicit unitary Clifford generator $S \in \mathrm{U}(2)$ on `MultiIdx ![2]`. -/
noncomputable def qubitS : Matrix.unitaryGroup (MultiIdx ![2]) ℂ := reindexTwoUnitary qubitS0

/-- Explicit unitary Clifford generator $T \in \mathrm{U}(2)$ on `MultiIdx ![2]`. -/
noncomputable def qubitT : Matrix.unitaryGroup (MultiIdx ![2]) ℂ := reindexTwoUnitary qubitT0

/-- Underlying matrix of `qubitS`. -/
theorem qubitS_val :
    qubitS.1 = Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm qubitS0Mat := by rfl

/-- Underlying matrix of `qubitT`. -/
theorem qubitT_val :
    qubitT.1 = Matrix.reindex multiTwoEquivFinTwo.symm multiTwoEquivFinTwo.symm qubitT0Mat := by rfl

/-- Involution relation $S^2 = 1$. -/
@[simp] theorem qubitS_sq : qubitS ^ 2 = 1 := by
  rw [qubitS, ← map_pow, show qubitS0 ^ 2 = 1 from Subtype.ext (by simpa [sq, qubitS0] using
    qubitS0Mat_mul_self), map_one]

/-- Involution relation $T^2 = 1$. -/
@[simp] theorem qubitT_sq : qubitT ^ 2 = 1 := by
  rw [qubitT, ← map_pow, show qubitT0 ^ 2 = 1 from Subtype.ext (by simpa [sq, qubitT0] using
    qubitT0Mat_mul_self), map_one]

/-- Self-inverse relation $S^{-1} = S$. -/
@[simp] theorem qubitS_inv : qubitS⁻¹ = qubitS :=
  mul_left_cancel (a := qubitS) (by rw [mul_inv_cancel, ← sq, qubitS_sq])

/-- Self-inverse relation $T^{-1} = T$. -/
@[simp] theorem qubitT_inv : qubitT⁻¹ = qubitT :=
  mul_left_cancel (a := qubitT) (by rw [mul_inv_cancel, ← sq, qubitT_sq])

/-- Order-three relation $(ST)^3 = 1$. -/
@[simp] theorem qubitS_mul_qubitT_pow_three : (qubitS * qubitT) ^ 3 = 1 := by
  rw [qubitS, qubitT, ← map_mul, ← map_pow, show (qubitS0 * qubitT0) ^ 3 = 1 from Subtype.ext (by
    simpa [qubitS0, qubitT0] using qubitS0Mat_mul_qubitT0Mat_pow_three), map_one]

/-- Braid relation $STS = TST$. -/
theorem qubitS_mul_qubitT_mul_qubitS : qubitS * qubitT * qubitS = qubitT * qubitS * qubitT := by
  have h2 : qubitS * qubitT * qubitS * (qubitT * qubitS * qubitT) = 1 := by
    simpa [pow_three, mul_assoc] using qubitS_mul_qubitT_pow_three
  simpa [mul_inv_rev, mul_assoc] using eq_inv_of_mul_eq_one_left h2

private lemma pauliPMat_two : pauliPMat 2 = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliQMat_two : pauliQMat 2 = Matrix.of ![![1, 0], ![0, -1]] := by
  have hw : omega 2 = -1 := by simpa using omega_two_mul_pow 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [hw]
private lemma weylOp_two_one_one :
    weylOp ![2] ![1] ![0] * weylOp ![2] ![0] ![1] = weylOp ![2] ![1] ![1] := by
  rw [weylOp_mul, show (⟨∏ i : Fin 1, (omega ((![2] : Fin 1 → ℕ) i)) ^
      ((![0] : Fin 1 → ℤ) i * (![0] : Fin 1 → ℤ) i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩ : unitary ℂ) = 1 from
    Subtype.ext (by simp), scalarUnit_one, one_mul]; congr 1 <;> ext i <;> fin_cases i <;> simp

/-- Conjugation of $P_2$ by $S$: $S P_2 S^{-1} = Q_2$. -/
theorem qubitS_conj_pauliP :
    qubitS * weylOp ![2] ![1] ![0] * qubitS⁻¹ = weylOp ![2] ![0] ![1] := by
  have hu : qubitS0 * pauliP 2 * qubitS0 = pauliQ 2 := Subtype.ext (by
    simp only [Submonoid.coe_mul, qubitS0, pauliP_val, pauliQ_val]
    rw [qubitS0Mat_def, pauliPMat_two, pauliQMat_two, smul_sqrt2_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  rw [qubitS_inv, ← reindexTwoUnitary_weyl 1 0, ← reindexTwoUnitary_weyl 0 1]
  simp only [zpow_one, zpow_zero, mul_one, one_mul]; rw [qubitS, ← map_mul, ← map_mul, hu]

/-- Conjugation of $Q_2$ by $S$: $S Q_2 S^{-1} = P_2$. -/
theorem qubitS_conj_pauliQ :
    qubitS * weylOp ![2] ![0] ![1] * qubitS⁻¹ = weylOp ![2] ![1] ![0] := by
  have h : qubitS * (qubitS * weylOp ![2] ![1] ![0] * qubitS) * qubitS =
      (qubitS ^ 2) * weylOp ![2] ![1] ![0] * (qubitS ^ 2) := by simp only [sq, mul_assoc]
  rw [← qubitS_conj_pauliP, qubitS_inv, h, qubitS_sq, one_mul, mul_one]

/-- Conjugation of $P_2$ by $T$: $T P_2 T^{-1} = -P_2$. -/
theorem qubitT_conj_pauliP :
    qubitT * weylOp ![2] ![1] ![0] * qubitT⁻¹ =
      scalarUnit (MultiIdx ![2]) ⟨-1, Unitary.mem_iff_star_mul_self.mpr (by simp)⟩ *
        weylOp ![2] ![1] ![0] := by
  have hu : qubitT0 * pauliP 2 * qubitT0 =
      scalarUnit (Fin 2) ⟨-1, Unitary.mem_iff_star_mul_self.mpr (by simp)⟩ * pauliP 2 :=
    Subtype.ext (by
      simp only [Submonoid.coe_mul, qubitT0, pauliP_val, scalarUnit_val, smul_mul_assoc, one_mul]
      rw [qubitT0Mat_def, pauliPMat_two, smul_sqrt2_conj]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
  rw [qubitT_inv, ← reindexTwoUnitary_weyl 1 0]; simp only [zpow_one, zpow_zero, mul_one]
  rw [qubitT, ← map_mul, ← map_mul, hu, map_mul, reindexTwoUnitary_scalarUnit]

/-- Conjugation of $Q_2$ by $T$: $T Q_2 T^{-1} = -i P_2 Q_2$. -/
theorem qubitT_conj_pauliQ :
    qubitT * weylOp ![2] ![0] ![1] * qubitT⁻¹ =
      scalarUnit (MultiIdx ![2])
        ⟨-Complex.I, Unitary.mem_iff_star_mul_self.mpr (by simp [RCLike.star_def])⟩ *
        weylOp ![2] ![1] ![1] := by
  have hu : qubitT0 * pauliQ 2 * qubitT0 =
      scalarUnit (Fin 2)
        ⟨-Complex.I, Unitary.mem_iff_star_mul_self.mpr (by simp [RCLike.star_def])⟩ *
        (pauliP 2 * pauliQ 2) := Subtype.ext (by
    simp only [Submonoid.coe_mul, qubitT0, pauliP_val, pauliQ_val, scalarUnit_val,
      smul_mul_assoc, one_mul]
    rw [qubitT0Mat_def, pauliPMat_two, pauliQMat_two, smul_sqrt2_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
  rw [qubitT_inv, ← reindexTwoUnitary_weyl 0 1]; simp only [zpow_zero, zpow_one, one_mul]
  rw [qubitT, ← map_mul, ← map_mul, hu, map_mul, reindexTwoUnitary_scalarUnit, map_mul]
  have hP := reindexTwoUnitary_weyl 1 0; have hQ := reindexTwoUnitary_weyl 0 1
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hP hQ; rw [hP, hQ, weylOp_two_one_one]

private lemma zmod2_val_intCast (x : ℤ) : (((x : ZMod 2).val : ℤ) : ZMod 2) = (x : ZMod 2) := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
private lemma weylOp_two_mod_eq (a b : Fin 1 → ℤ) :
    weylOp ![2] a b = weylOp ![2] ![((a 0 : ZMod 2).val : ℤ)] ![((b 0 : ZMod 2).val : ℤ)] :=
  weylOp_congr ![2]
    (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact (zmod2_val_intCast _).symm)
    (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact (zmod2_val_intCast _).symm)

private lemma mem_cliffordGroup_two_of_gen_conj {U : Matrix.unitaryGroup (MultiIdx ![2]) ℂ}
    (hU_inv : U⁻¹ = U)
    (hP : U * weylOp ![2] ![1] ![0] * U⁻¹ ∈ heisenbergGroup ![2])
    (hQ : U * weylOp ![2] ![0] ![1] * U⁻¹ ∈ heisenbergGroup ![2]) : U ∈ cliffordGroup ![2] := by
  have hPQ : U * weylOp ![2] ![1] ![1] * U⁻¹ ∈ heisenbergGroup ![2] := by
    rw [show U * weylOp ![2] ![1] ![1] * U⁻¹ =
        (U * weylOp ![2] ![1] ![0] * U⁻¹) * (U * weylOp ![2] ![0] ![1] * U⁻¹) by
      rw [← weylOp_two_one_one]; simp only [mul_assoc, inv_mul_cancel_left]]
    exact (heisenbergGroup ![2]).mul_mem hP hQ
  have hW : ∀ a b : Fin 1 → ℤ, U * weylOp ![2] a b * U⁻¹ ∈ heisenbergGroup ![2] := fun a b ↦ by
    rw [weylOp_two_mod_eq a b]
    have ha : (a 0 : ZMod 2).val < 2 := ZMod.val_lt _
    have hb : (b 0 : ZMod 2).val < 2 := ZMod.val_lt _
    interval_cases (a 0 : ZMod 2).val <;> interval_cases (b 0 : ZMod 2).val
    · rw [show (![((0 : ℕ) : ℤ)] : Fin 1 → ℤ) = 0 by ext i; fin_cases i; simp,
        weylOp_zero, mul_one, mul_inv_cancel]; exact (heisenbergGroup ![2]).one_mem
    · simpa using hQ
    · simpa using hP
    · simpa using hPQ
  have hconj : ∀ g ∈ heisenbergGroup ![2], U * g * U⁻¹ ∈ heisenbergGroup ![2] := fun g hg ↦ by
    rcases (mem_heisenbergGroup_iff ![2] g).mp hg with ⟨z, a, b, rfl⟩
    rw [show U * (scalarUnit (MultiIdx ![2]) z * weylOp ![2] a b) * U⁻¹ =
      scalarUnit (MultiIdx ![2]) z * (U * weylOp ![2] a b * U⁻¹) by
      rw [← mul_assoc U (scalarUnit _ z), ← scalarUnit_comm _ z U]; simp only [mul_assoc]]
    exact (heisenbergGroup ![2]).mul_mem (scalarUnit_mem_heisenbergGroup ![2] z) (hW a b)
  rw [mem_cliffordGroup_iff]; intro g; refine ⟨hconj g, fun hg ↦ ?_⟩
  have hU2 : U * U = 1 := by simpa [hU_inv] using inv_mul_cancel U
  have hback := hconj (U * g * U⁻¹) hg
  rwa [show U * (U * g * U⁻¹) * U⁻¹ = (U * U) * g * (U⁻¹ * U⁻¹) by simp only [mul_assoc],
    hU_inv, hU2, one_mul, mul_one] at hback

/-- $S$ belongs to the single-qubit Clifford group $\mathcal{C}_2$. -/
theorem qubitS_mem_cliffordGroup : qubitS ∈ cliffordGroup ![2] :=
  mem_cliffordGroup_two_of_gen_conj qubitS_inv
    (by rw [qubitS_conj_pauliP]; exact weylOp_mem_heisenbergGroup ![2] ![0] ![1])
    (by rw [qubitS_conj_pauliQ]; exact weylOp_mem_heisenbergGroup ![2] ![1] ![0])

/-- $T$ belongs to the single-qubit Clifford group $\mathcal{C}_2$. -/
theorem qubitT_mem_cliffordGroup : qubitT ∈ cliffordGroup ![2] :=
  mem_cliffordGroup_two_of_gen_conj qubitT_inv
    (by rw [qubitT_conj_pauliP]; exact (heisenbergGroup ![2]).mul_mem
          (scalarUnit_mem_heisenbergGroup ![2] _) (weylOp_mem_heisenbergGroup ![2] ![1] ![0]))
    (by rw [qubitT_conj_pauliQ]; exact (heisenbergGroup ![2]).mul_mem
          (scalarUnit_mem_heisenbergGroup ![2] _) (weylOp_mem_heisenbergGroup ![2] ![1] ![1]))

/-- Element $S$ packaged inside `cliffordGroup ![2]`. -/
noncomputable def qubitSClifford : cliffordGroup ![2] := ⟨qubitS, qubitS_mem_cliffordGroup⟩

/-- Element $T$ packaged inside `cliffordGroup ![2]`. -/
noncomputable def qubitTClifford : cliffordGroup ![2] := ⟨qubitT, qubitT_mem_cliffordGroup⟩

/-- Underlying unitary of `qubitSClifford` is `qubitS`. -/
@[simp] theorem qubitSClifford_val : qubitSClifford.1 = qubitS := by rfl

/-- Underlying unitary of `qubitTClifford` is `qubitT`. -/
@[simp] theorem qubitTClifford_val : qubitTClifford.1 = qubitT := by rfl

/-! ### $\mathrm{SL}(2, \mathbb{Z}_2)$ generators and the splitting homomorphism $\vartheta$ -/

private abbrev SL2Z2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)

/-- First generator $s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of
$\mathrm{SL}(2, \mathbb{Z}_2)$. -/
def qubitSL2S : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], by decide⟩

/-- Second generator $t = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ of
$\mathrm{SL}(2, \mathbb{Z}_2)$. -/
def qubitSL2T : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩

private lemma sl2_cases (g : SL2Z2) :
    g = 1 ∨ g = qubitSL2S ∨ g = qubitSL2T ∨ g = qubitSL2S * qubitSL2T ∨
      g = qubitSL2T * qubitSL2S ∨ g = qubitSL2S * qubitSL2T * qubitSL2S := by
  have hm : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 → M = 1 ∨ M = qubitSL2S.1 ∨
      M = qubitSL2T.1 ∨ M = (qubitSL2S * qubitSL2T).1 ∨ M = (qubitSL2T * qubitSL2S).1 ∨
      M = (qubitSL2S * qubitSL2T * qubitSL2S).1 := by decide
  rcases hm g.1 g.2 with h | h | h | h | h | h <;>
    simp [Matrix.SpecialLinearGroup.ext_iff, h]

private noncomputable def sl2Eval (a b c d : Bool) : cliffordGroup ![2] :=
  if a then (if d then qubitSClifford else qubitSClifford * qubitTClifford)
  else if b then (if c then 1 else qubitSClifford * qubitTClifford * qubitSClifford)
  else if c then qubitTClifford else qubitTClifford * qubitSClifford
private noncomputable def qubitSL2Fun (g : SL2Z2) : cliffordGroup ![2] :=
  sl2Eval (decide (g.1 0 0 = 0)) (decide (g.1 0 1 = 0))
    (decide (g.1 1 0 = 0)) (decide (g.1 1 1 = 0))
private lemma clifford_SS : qubitSClifford * qubitSClifford = 1 :=
  Subtype.ext (by simpa [sq] using qubitS_sq)
private lemma clifford_TT : qubitTClifford * qubitTClifford = 1 :=
  Subtype.ext (by simpa [sq] using qubitT_sq)
private lemma clifford_TST :
    qubitTClifford * qubitSClifford * qubitTClifford =
      qubitSClifford * qubitTClifford * qubitSClifford :=
  Subtype.ext qubitS_mul_qubitT_mul_qubitS.symm

private lemma qubitSL2Fun_mul_s (g : SL2Z2) :
    qubitSL2Fun (g * qubitSL2S) = qubitSL2Fun g * qubitSClifford := by
  rcases sl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul]; change qubitSL2Fun qubitSL2S = 1 * qubitSClifford; rw [one_mul]; rfl
  · rw [show qubitSL2S * qubitSL2S = 1 from Subtype.ext (by decide)]; exact clifford_SS.symm
  · rfl
  · rfl
  · rw [show qubitSL2T * qubitSL2S * qubitSL2S = qubitSL2T from Subtype.ext (by decide)]
    change qubitTClifford = _ * _ * _; rw [mul_assoc, clifford_SS, mul_one]
  · rw [show qubitSL2S * qubitSL2T * qubitSL2S * qubitSL2S = qubitSL2S * qubitSL2T from
      Subtype.ext (by decide)]
    change qubitSClifford * qubitTClifford = _ * _ * _ * _; rw [mul_assoc, clifford_SS, mul_one]

private lemma qubitSL2Fun_mul_t (g : SL2Z2) :
    qubitSL2Fun (g * qubitSL2T) = qubitSL2Fun g * qubitTClifford := by
  rcases sl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul]; change qubitSL2Fun qubitSL2T = 1 * qubitTClifford; rw [one_mul]; rfl
  · rfl
  · rw [show qubitSL2T * qubitSL2T = 1 from Subtype.ext (by decide)]; exact clifford_TT.symm
  · rw [show qubitSL2S * qubitSL2T * qubitSL2T = qubitSL2S from Subtype.ext (by decide)]
    change qubitSClifford = _ * _ * _; rw [mul_assoc, clifford_TT, mul_one]
  · rw [show qubitSL2T * qubitSL2S * qubitSL2T = qubitSL2S * qubitSL2T * qubitSL2S from
      Subtype.ext (by decide)]; exact clifford_TST.symm
  · rw [show qubitSL2S * qubitSL2T * qubitSL2S * qubitSL2T = qubitSL2T * qubitSL2S from
      Subtype.ext (by decide)]
    change qubitTClifford * qubitSClifford = _ * _ * _ * _
    rw [← clifford_TST, mul_assoc, clifford_TT, mul_one]

/-- Explicit homomorphism $\vartheta : \mathrm{SL}(2, \mathbb{Z}_2) \to^* \mathcal{C}_2$ mapping
$s \mapsto S$ and $t \mapsto T$. -/
noncomputable def qubitSL2Hom :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) →* cliffordGroup ![2] where
  toFun := qubitSL2Fun
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases sl2_cases g₂ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [mul_one]; change qubitSL2Fun g₁ = qubitSL2Fun g₁ * 1; rw [mul_one]
    · exact qubitSL2Fun_mul_s g₁
    · exact qubitSL2Fun_mul_t g₁
    · rw [← mul_assoc, qubitSL2Fun_mul_t, qubitSL2Fun_mul_s]; change _ = _ * (_ * _); rw [mul_assoc]
    · rw [← mul_assoc, qubitSL2Fun_mul_s, qubitSL2Fun_mul_t]; change _ = _ * (_ * _); rw [mul_assoc]
    · rw [← mul_assoc g₁, ← mul_assoc g₁, qubitSL2Fun_mul_s, qubitSL2Fun_mul_t,
        qubitSL2Fun_mul_s]; change _ = _ * (_ * _ * _); simp only [mul_assoc]

/-- Value of `qubitSL2Hom` on the first generator $s$. -/
@[simp] theorem qubitSL2Hom_s : qubitSL2Hom qubitSL2S = qubitSClifford := by rw [qubitSL2Hom]; rfl

/-- Value of `qubitSL2Hom` on the second generator $t$. -/
@[simp] theorem qubitSL2Hom_t : qubitSL2Hom qubitSL2T = qubitTClifford := by rw [qubitSL2Hom]; rfl

/-! ### Symplectic section verification and Proposition 6.1 (`\label{two}`) -/

private def sGenSMat : SMat ![2] := ⟨fun _ _ ↦ Matrix.of ![![0, 1], ![1, 0]]⟩
private def tGenSMat : SMat ![2] := ⟨fun _ _ ↦ Matrix.of ![![1, 1], ![0, 1]]⟩

private lemma symp_two_of_det_mod (A : SMat ![2])
    (hdet : (2 : ℤ) ∣ (A.blk 0 0 0 0 * A.blk 0 0 1 1 - A.blk 0 0 1 0 * A.blk 0 0 0 1 - 1)) :
    (A.adjoint * SMat.J ![2] * A).Congruent (SMat.J ![2]) := by
  rw [SMat.congruent_iff_gcd]; intro i j α β
  obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [SMat.mul_J_mul_blk, Fin.sum_univ_one, smatMulCoeff_self_left, Nat.cast_one, one_smul,
    SMat.adjoint_blk, SMat.J_blk, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim,
    show Nat.gcd ((![2] : Fin 1 → ℕ) 0) ((![2] : Fin 1 → ℕ) 0) = 2 by decide]
  revert α β; refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      J2_zero_zero, J2_zero_one, J2_one_zero, J2_one_one]
  · ring_nf; simp
  · convert hdet using 1; ring
  · convert dvd_neg.mpr hdet using 1; ring
  · ring_nf; simp

private lemma smat_two_actFst (A : SMat ![2]) (a b : Fin 1 → ℤ) :
    A.actFst a b = ![A.blk 0 0 0 0 * a 0 + A.blk 0 0 0 1 * b 0] := by
  ext i; fin_cases i; simp [SMat.actFst_apply, SMat.toMatrix_apply]
private lemma smat_two_actSnd (A : SMat ![2]) (a b : Fin 1 → ℤ) :
    A.actSnd a b = ![A.blk 0 0 1 0 * a 0 + A.blk 0 0 1 1 * b 0] := by
  ext i; fin_cases i; simp [SMat.actSnd_apply, SMat.toMatrix_apply]

private lemma isSympAction_two_of_gens {U : Matrix.unitaryGroup (MultiIdx ![2]) ℂ}
    {H : SMat ![2]} {h : Sp ![2]} (hH : SQuot.mk ![2] H = h.val)
    (hP : ∃ z : unitary ℂ, U * weylOp ![2] ![1] ![0] * U⁻¹ =
      scalarUnit (MultiIdx ![2]) z * weylOp ![2] (H.actFst ![1] ![0]) (H.actSnd ![1] ![0]))
    (hQ : ∃ z : unitary ℂ, U * weylOp ![2] ![0] ![1] * U⁻¹ =
      scalarUnit (MultiIdx ![2]) z * weylOp ![2] (H.actFst ![0] ![1]) (H.actSnd ![0] ![1])) :
    IsSympAction ![2] (adUnit U) h := by
  refine isSympAction_of_rep ![2] hH fun a b ↦ ?_
  let a' : Fin 1 → ℤ := ![((a 0 : ZMod 2).val : ℤ)]
  let b' : Fin 1 → ℤ := ![((b 0 : ZMod 2).val : ℤ)]
  have hmod : ∀ j, (a j : ZMod (![2] j)) = a' j ∧ (b j : ZMod (![2] j)) = b' j := fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact ⟨(zmod2_val_intCast _).symm, (zmod2_val_intCast _).symm⟩
  rw [weylOp_two_mod_eq a b, weylOp_congr ![2] (a₁ := H.actFst a b) (b₁ := H.actSnd a b)
    (a₂ := H.actFst a' b') (b₂ := H.actSnd a' b')
    (fun i ↦ SMat.actFst_congruent (SMat.congruent_refl H) hmod i)
    (fun i ↦ SMat.actSnd_congruent (SMat.congruent_refl H) hmod i)]
  have ha_lt : (a 0 : ZMod 2).val < 2 := ZMod.val_lt _
  have hb_lt : (b 0 : ZMod 2).val < 2 := ZMod.val_lt _
  dsimp only [a', b']
  interval_cases (a 0 : ZMod 2).val <;> interval_cases (b 0 : ZMod 2).val <;>
    simp only [Nat.cast_zero, Nat.cast_one]
  · exact ⟨1, by rw [show (![(0 : ℤ)] : Fin 1 → ℤ) = 0 by ext i; fin_cases i; rfl,
      weylOp_zero, SMat.actFst_zero, SMat.actSnd_zero, weylOp_zero]; simp [OneMemClass.coe_one]⟩
  · rcases hQ with ⟨z, hz⟩
    exact ⟨z, by simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hz⟩
  · rcases hP with ⟨z, hz⟩
    exact ⟨z, by simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hz⟩
  · rcases hP with ⟨z₁, hz₁⟩; rcases hQ with ⟨z₂, hz₂⟩
    let w : unitary ℂ :=
      ⟨∏ i, (omega ((![2] : Fin 1 → ℕ) i)) ^ (H.actFst ![0] ![1] i * H.actSnd ![1] ![0] i),
        Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary _ _⟩
    have h11 : U * weylOp ![2] ![1] ![1] * U⁻¹ = scalarUnit (MultiIdx ![2]) (z₁ * z₂ * w) *
        weylOp ![2] (H.actFst ![1] ![1]) (H.actSnd ![1] ![1]) := by
      rw [← weylOp_two_one_one, show U * (weylOp ![2] ![1] ![0] * weylOp ![2] ![0] ![1]) * U⁻¹ =
          (U * weylOp ![2] ![1] ![0] * U⁻¹) * (U * weylOp ![2] ![0] ![1] * U⁻¹) by
        simp only [mul_assoc, inv_mul_cancel_left], hz₁, hz₂, mul_assoc (scalarUnit _ z₁),
        ← mul_assoc (weylOp _ _ _), ← scalarUnit_comm _ z₂, mul_assoc (scalarUnit _ z₂),
        ← mul_assoc (scalarUnit _ z₁), scalarUnit_mul, weylOp_mul, ← mul_assoc, scalarUnit_mul,
        ← SMat.actFst_add, ← SMat.actSnd_add,
        show (![1] : Fin 1 → ℤ) + ![0] = ![1] by ext i; fin_cases i; simp,
        show (![0] : Fin 1 → ℤ) + ![1] = ![1] by ext i; fin_cases i; simp]
    exact ⟨z₁ * z₂ * w, by simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val h11⟩

private lemma spTwo_symm_eq (A : SMat ![2])
    (hA : (A.adjoint * SMat.J ![2] * A).Congruent (SMat.J ![2])) (g : SL2Z2)
    (hg : spSingletonTwoEquiv (Sp.mkOfSMat A hA) = g) :
    spSingletonTwoEquiv.symm g = Sp.mkOfSMat A hA := by rw [← hg, MulEquiv.symm_apply_apply]

private lemma isSympAction_qubitS :
    IsSympAction ![2] (adUnit qubitS) (spSingletonTwoEquiv.symm qubitSL2S) := by
  rw [spTwo_symm_eq sGenSMat (symp_two_of_det_mod sGenSMat (by decide)) qubitSL2S (by
    apply Subtype.ext; ext α β; rw [spSingletonTwoEquiv_mkOfSMat_apply]
    fin_cases α <;> fin_cases β <;> decide)]
  refine isSympAction_two_of_gens (Sp.mkOfSMat_val _ _).symm ⟨1, ?_⟩ ⟨1, ?_⟩
  · simp only [smat_two_actFst, smat_two_actSnd, sGenSMat]; simpa using qubitS_conj_pauliP
  · simp only [smat_two_actFst, smat_two_actSnd, sGenSMat]; simpa using qubitS_conj_pauliQ

private lemma isSympAction_qubitT :
    IsSympAction ![2] (adUnit qubitT) (spSingletonTwoEquiv.symm qubitSL2T) := by
  rw [spTwo_symm_eq tGenSMat (symp_two_of_det_mod tGenSMat (by decide)) qubitSL2T (by
    apply Subtype.ext; ext α β; rw [spSingletonTwoEquiv_mkOfSMat_apply]
    fin_cases α <;> fin_cases β <;> decide)]
  refine isSympAction_two_of_gens (Sp.mkOfSMat_val _ _).symm ?_ ?_
  · simp only [smat_two_actFst, smat_two_actSnd, tGenSMat]
    exact ⟨_, by simpa using qubitT_conj_pauliP⟩
  · simp only [smat_two_actFst, smat_two_actSnd, tGenSMat]
    exact ⟨_, by simpa using qubitT_conj_pauliQ⟩

private noncomputable def adCliffordToProj2 : cliffordGroup ![2] →* projCliffordGroup ![2] where
  toFun U := ⟨adUnit U.1, (mem_projCliffordGroup_iff ![2] _).mpr ⟨U.1, U.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one adUnit); map_mul' _ _ := Subtype.ext (map_mul adUnit _ _)
private noncomputable def adCliffordToSp2 : cliffordGroup ![2] →* Sp ![2] :=
  (projCliffordToSp ![2]).comp adCliffordToProj2
private lemma adCliffordToSp2_surj : Function.Surjective adCliffordToSp2 := fun h ↦ by
  obtain ⟨φ, rfl⟩ := projCliffordToSp_surjective ![2] h
  rcases (mem_projCliffordGroup_iff ![2] φ.1).mp φ.2 with ⟨U, hU, hU_eq⟩
  exact ⟨⟨U, hU⟩, congrArg (projCliffordToSp ![2]) (Subtype.ext hU_eq)⟩
private lemma adCliffordToSp2_ker : adCliffordToSp2.ker = (cliffordToSp ![2]).ker := by
  ext U; rw [MonoidHom.mem_ker, adCliffordToSp2, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    mem_ker_projCliffordToSp_iff]
  exact (adUnit_mem_projHeisenbergGroup_iff ![2] U).trans (mem_ker_cliffordToSp_iff ![2] U).symm
private noncomputable def spKernelTwist2 : Sp ![2] ≃* Sp ![2] :=
  (QuotientGroup.quotientKerEquivOfSurjective adCliffordToSp2 adCliffordToSp2_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq adCliffordToSp2_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective (cliffordToSp ![2])
        (cliffordToSp_surjective ![2])))
private lemma spKernelTwist2_ad (U : cliffordGroup ![2]) :
    spKernelTwist2 (adCliffordToSp2 U) = cliffordToSp ![2] U := by
  dsimp only [spKernelTwist2]; rw [MulEquiv.trans_apply, MulEquiv.trans_apply,
    show (QuotientGroup.quotientKerEquivOfSurjective adCliffordToSp2 adCliffordToSp2_surj).symm
      (adCliffordToSp2 U) = QuotientGroup.mk U by
      rw [MulEquiv.symm_apply_eq]; exact (QuotientGroup.kerLift_mk adCliffordToSp2 U).symm]
  exact QuotientGroup.kerLift_mk (cliffordToSp ![2]) U

/-- The adjoint action of `qubitSL2Hom g` realizes `spSingletonTwoEquiv.symm g` for every
$g \in \mathrm{SL}(2, \mathbb{Z}_2)$. -/
theorem isSympAction_qubitSL2Hom (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) :
    IsSympAction ![2] (adUnit (qubitSL2Hom g).1) (spSingletonTwoEquiv.symm g) := by
  have hs : adCliffordToSp2 qubitSClifford = spSingletonTwoEquiv.symm qubitSL2S :=
    (projCliffordToSp_eq_iff ![2] (adCliffordToProj2 qubitSClifford) _).mpr isSympAction_qubitS
  have ht : adCliffordToSp2 qubitTClifford = spSingletonTwoEquiv.symm qubitSL2T :=
    (projCliffordToSp_eq_iff ![2] (adCliffordToProj2 qubitTClifford) _).mpr isSympAction_qubitT
  have had : adCliffordToSp2 (qubitSL2Hom g) = spSingletonTwoEquiv.symm g := by
    rcases sl2_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [map_mul, hs, ht]
  exact (projCliffordToSp_eq_iff ![2] (adCliffordToProj2 (qubitSL2Hom g)) _).mp had

/-- Proposition 6.1 (`\label{two}`, linear splitting): explicit right splitting of
$1 \to \mathcal{H}_2 \to \mathcal{C}_2 \to \mathrm{Sp}_{[2]} \to 1$. -/
noncomputable def qubitCliffordSplitting : (cliffordExtension ![2]).Splitting where
  toMonoidHom := (qubitSL2Hom.comp spSingletonTwoEquiv.toMonoidHom).comp
    spKernelTwist2.symm.toMonoidHom
  rightInverse_rightHom g := by
    rw [cliffordExtension_rightHom]
    change cliffordToSp ![2] (qubitSL2Hom (spSingletonTwoEquiv (spKernelTwist2.symm g))) = g
    rw [← spKernelTwist2_ad, adCliffordToSp2, MonoidHom.comp_apply,
      (projCliffordToSp_eq_iff ![2] (adCliffordToProj2 _) _).mpr (by
        have h := isSympAction_qubitSL2Hom (spSingletonTwoEquiv (spKernelTwist2.symm g))
        rwa [MulEquiv.symm_apply_apply] at h), MulEquiv.apply_symm_apply]

/-- Proposition 6.1 (`\label{two}`, projective splitting): explicit right splitting of
$1 \to \overline{\mathcal{H}}_2 \to \overline{\mathcal{C}}_2 \to \mathrm{Sp}_{[2]} \to 1$. -/
noncomputable def qubitProjCliffordSplitting : (projCliffordExtension ![2]).Splitting where
  toMonoidHom := (cliffordToProjClifford ![2]).comp qubitCliffordSplitting.toMonoidHom
  rightInverse_rightHom g := by
    rw [projCliffordExtension_rightHom]
    change projCliffordToSp ![2] (cliffordToProjClifford ![2] (qubitCliffordSplitting g)) = g
    rw [← cliffordToSp_apply, ← cliffordExtension_rightHom]
    exact qubitCliffordSplitting.rightHom_splitting g

/-- Proposition 6.1 (`\label{two}`): the single-qubit linear Clifford exact sequence splits. -/
theorem nonempty_qubitCliffordSplitting : Nonempty (cliffordExtension ![2]).Splitting :=
  ⟨qubitCliffordSplitting⟩

/-- Proposition 6.1 (`\label{two}`): the single-qubit projective Clifford exact sequence splits. -/
theorem nonempty_qubitProjCliffordSplitting : Nonempty (projCliffordExtension ![2]).Splitting :=
  ⟨qubitProjCliffordSplitting⟩

end Papers.arxiv_2606_08215
