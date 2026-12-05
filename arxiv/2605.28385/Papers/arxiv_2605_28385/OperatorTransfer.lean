module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Quaternion

/-!
# Quaternionic Module Conventions and Exact Operator-Norm Transfer

This module formalizes Sections 2.1–2.2 of Athmouni, Brahmia, Fajraoui, and Mabrouk
(`arXiv:2605.28385`) under standard Lean axioms:

- Left and right $\mathbb{H}$-module structures on $\mathbb{H}^n$ and their anti-isomorphic
  interchange via quaternionic conjugation (`def:modules`).
- Componentwise conjugation $\Phi_{\mathrm{conj}} : \mathbb{H}^n \to \mathbb{H}^n$ as a real
  linear isometric involution (`def:phi_conj`, `lem:phi_conj_props`).
- Exact operator-norm transfer $\|T^L\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}$ for bounded
  right-$\mathbb{H}$-linear operators $T : \mathbb{H}^n \to \mathbb{H}^n$ (`thm:norm_transfer`).
- Exact localized cochain norm and induced $k_1 \to k_2$ operator-norm transfer for bilinear
  corrections $\Omega$ and the $3 \to 2$ homotopy operator $T$ (`cor:homotopy_transfer`).
-/

@[expose] public section

open scoped Quaternion RightActions

namespace Papers.arxiv_2605_28385

/-- Canonical quaternionic Hilbert state space $\mathbb{H}^n$ indexed by `ι`. -/
abbrev QuatVec (ι : Type*) :=
  PiLp 2 fun _ : ι ↦ ℍ

section ModuleConventions

variable {ι : Type*}

/-- Left $\mathbb{H}$-scalar action induced from the right $\mathbb{H}$-module structure via the
anti-isomorphism $a \mapsto \bar{a}$ (`def:modules`): $a \cdot_L x := x \cdot_R \bar{a}$. -/
def leftSmulFromRight (a : ℍ) (x : QuatVec ι) : QuatVec ι :=
  x <• star a

/-- Right $\mathbb{H}$-scalar action induced from the left $\mathbb{H}$-module structure via the
anti-isomorphism $a \mapsto \bar{a}$ (`def:modules`): $x \cdot_R a := \bar{a} \cdot_L x$. -/
def rightSmulFromLeft (x : QuatVec ι) (a : ℍ) : QuatVec ι :=
  star a • x

@[simp]
theorem leftSmulFromRight_apply (a : ℍ) (x : QuatVec ι) (i : ι) :
    leftSmulFromRight a x i = x i * star a :=
  rfl

@[simp]
theorem rightSmulFromLeft_apply (x : QuatVec ι) (a : ℍ) (i : ι) :
    rightSmulFromLeft x a i = star a * x i :=
  rfl

theorem leftSmulFromRight_mul (a b : ℍ) (x : QuatVec ι) :
    leftSmulFromRight (a * b) x = leftSmulFromRight a (leftSmulFromRight b x) := by
  ext i : 1
  simp [leftSmulFromRight_apply, star_mul, mul_assoc]

theorem rightSmulFromLeft_mul (x : QuatVec ι) (a b : ℍ) :
    rightSmulFromLeft x (a * b) = rightSmulFromLeft (rightSmulFromLeft x a) b := by
  ext i : 1
  simp [rightSmulFromLeft_apply, star_mul, mul_assoc]

variable (ι) in
/-- Componentwise quaternionic conjugation $\Phi_{\mathrm{conj}} : \mathbb{H}^n \to \mathbb{H}^n$
bundled as a real linear isometric equivalence (`def:phi_conj`, `lem:phi_conj_props`). -/
def phiConj [Fintype ι] : QuatVec ι ≃ₗᵢ[ℝ] QuatVec ι where
  toFun x := WithLp.toLp 2 fun i ↦ star (x i)
  map_add' x y := by ext i : 1; simp
  map_smul' r x := by ext i : 1; simp
  invFun x := WithLp.toLp 2 fun i ↦ star (x i)
  left_inv x := by ext i : 1; simp
  right_inv x := by ext i : 1; simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp

@[simp]
theorem phiConj_apply [Fintype ι] (x : QuatVec ι) (i : ι) :
    phiConj ι x i = star (x i) :=
  rfl

@[simp]
theorem phiConj_symm_eq [Fintype ι] :
    (phiConj ι).symm = phiConj ι :=
  rfl

/-- `lem:phi_conj_props` (i): $\Phi_{\mathrm{conj}}$ is an isometry on $\mathbb{H}^n$. -/
theorem norm_phiConj [Fintype ι] (x : QuatVec ι) :
    ‖phiConj ι x‖ = ‖x‖ :=
  (phiConj ι).norm_map x

/-- `lem:phi_conj_props` (ii): $\Phi_{\mathrm{conj}}$ is an involution. -/
@[simp]
theorem phiConj_phiConj [Fintype ι] (x : QuatVec ι) :
    phiConj ι (phiConj ι x) = x :=
  (phiConj ι).left_inv x

/-- `lem:phi_conj_props` (ii): $\Phi_{\mathrm{conj}}$ is bijective. -/
theorem phiConj_bijective [Fintype ι] :
    Function.Bijective (phiConj ι) :=
  (phiConj ι).bijective

/-- `lem:phi_conj_props` (iii):
$\Phi_{\mathrm{conj}}(x \cdot a) = \bar{a} \cdot \Phi_{\mathrm{conj}}(x)$. -/
@[simp]
theorem phiConj_op_smul [Fintype ι] (x : QuatVec ι) (a : ℍ) :
    phiConj ι (x <• a) = star a • phiConj ι x := by
  ext i : 1
  simp [star_mul]

/-- `lem:phi_conj_props` (iv):
$\Phi_{\mathrm{conj}}(a \cdot x) = \Phi_{\mathrm{conj}}(x) \cdot \bar{a}$. -/
@[simp]
theorem phiConj_smul [Fintype ι] (a : ℍ) (x : QuatVec ι) :
    phiConj ι (a • x) = phiConj ι x <• star a := by
  ext i : 1
  simp [star_mul]

end ModuleConventions

section OperatorNormTransfer

variable {ι : Type*} [Fintype ι]

/-- Given a bounded right-$\mathbb{H}$-linear operator $T : \mathbb{H}^n \to \mathbb{H}^n$,
`conjRightToLeft T` is the conjugated operator
$T^L := \Phi_{\mathrm{conj}} \circ T \circ \Phi_{\mathrm{conj}}$, which is bounded and
left-$\mathbb{H}$-linear (`thm:norm_transfer`). -/
noncomputable def conjRightToLeft (T : QuatVec ι →L[ℍᵐᵒᵖ] QuatVec ι) :
    QuatVec ι →L[ℍ] QuatVec ι where
  toLinearMap :=
    { toFun := fun y ↦ phiConj ι (T (phiConj ι y))
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun a y ↦ by
        simp only [RingHom.id_apply]
        rw [phiConj_smul, T.map_smul, phiConj_op_smul, star_star] }
  cont := (phiConj ι).continuous.comp (T.continuous.comp (phiConj ι).continuous)

@[simp]
theorem conjRightToLeft_apply (T : QuatVec ι →L[ℍᵐᵒᵖ] QuatVec ι) (y : QuatVec ι) :
    conjRightToLeft T y = phiConj ι (T (phiConj ι y)) :=
  rfl

/-- `thm:norm_transfer` (i): $T^L(a \cdot y) = a \cdot T^L(y)$ for all $y \in \mathbb{H}^n$ and
$a \in \mathbb{H}$. -/
theorem conjRightToLeft_smul (T : QuatVec ι →L[ℍᵐᵒᵖ] QuatVec ι) (a : ℍ) (y : QuatVec ι) :
    conjRightToLeft T (a • y) = a • conjRightToLeft T y :=
  (conjRightToLeft T).map_smul a y

/-- `thm:norm_transfer` (ii): exact operator-norm equality
$\|T^L\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}$. -/
@[simp]
theorem opNorm_conjRightToLeft (T : QuatVec ι →L[ℍᵐᵒᵖ] QuatVec ι) :
    ‖(conjRightToLeft T).restrictScalars ℝ‖ = ‖T.restrictScalars ℝ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.restrictScalars ℝ)) fun y ↦ ?_
    change ‖conjRightToLeft T y‖ ≤ ‖T.restrictScalars ℝ‖ * ‖y‖
    rw [conjRightToLeft_apply, norm_phiConj]
    exact ((T.restrictScalars ℝ).le_opNorm (phiConj ι y)).trans_eq (by rw [norm_phiConj])
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg ((conjRightToLeft T).restrictScalars ℝ)) fun x ↦ ?_
    change ‖T x‖ ≤ ‖(conjRightToLeft T).restrictScalars ℝ‖ * ‖x‖
    have hx : T x = phiConj ι (conjRightToLeft T (phiConj ι x)) := by
      simp [conjRightToLeft_apply]
    rw [hx, norm_phiConj]
    exact (((conjRightToLeft T).restrictScalars ℝ).le_opNorm (phiConj ι x)).trans_eq
      (by rw [norm_phiConj])

/-- Unit-sphere supremum formula for the operator norm of a bounded right-$\mathbb{H}$-linear
operator on $\mathbb{H}^n$ (`Nonempty ι`). -/
theorem opNorm_rightLinear_eq_sSup [Nonempty ι] (T : QuatVec ι →L[ℍᵐᵒᵖ] QuatVec ι) :
    ‖T.restrictScalars ℝ‖ = sSup {r : ℝ | ∃ x : QuatVec ι, ‖x‖ = 1 ∧ r = ‖T x‖} := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : QuatVec ι := WithLp.toLp 2 (Pi.single i₀ (1 : ℍ))
  have he : ‖e‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : ι, ‖(Pi.single i₀ (1 : ℍ) : ι → ℍ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hi
        exact (hi (Finset.mem_univ i₀)).elim
    simpa [e] using hsum
  let S : Set ℝ := {r : ℝ | ∃ x : QuatVec ι, ‖x‖ = 1 ∧ r = ‖T x‖}
  have hne : S.Nonempty := ⟨‖T e‖, e, he, rfl⟩
  have hbdd : BddAbove S := ⟨‖T.restrictScalars ℝ‖, by
    rintro r ⟨x, hx, rfl⟩
    simpa [hx] using (T.restrictScalars ℝ).le_opNorm x⟩
  have hnonneg : 0 ≤ sSup S := (norm_nonneg (T e)).trans (le_csSup hbdd ⟨e, he, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u : QuatVec ι := (‖x‖⁻¹ : ℝ) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hmem : ‖T u‖ ≤ sSup S := le_csSup hbdd ⟨u, hu, rfl⟩
      have hTu : T u = (‖x‖⁻¹ : ℝ) • T x :=
        (T.restrictScalars ℝ).map_smul ‖x‖⁻¹ x
      rw [hTu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_le_iff₀ hpos, mul_comm] at hmem
      exact hmem
  · rintro r ⟨x, hx, rfl⟩
    simpa [hx] using (T.restrictScalars ℝ).le_opNorm x

/-- Conjugating a $k$-multilinear map on $\mathbb{H}^n$ by $\Phi_{\mathrm{conj}}$. -/
def conjCochain {k : ℕ} (ω : (Fin k → QuatVec ι) → QuatVec ι)
    (x : Fin k → QuatVec ι) : QuatVec ι :=
  phiConj ι (ω fun i ↦ phiConj ι (x i))

@[simp]
theorem conjCochain_apply {k : ℕ} (ω : (Fin k → QuatVec ι) → QuatVec ι)
    (x : Fin k → QuatVec ι) :
    conjCochain ω x = phiConj ι (ω fun i ↦ phiConj ι (x i)) :=
  rfl

@[simp]
theorem conjCochain_conjCochain {k : ℕ} (ω : (Fin k → QuatVec ι) → QuatVec ι) :
    conjCochain (conjCochain ω) = ω := by
  funext x
  simp [conjCochain_apply]

/-- Localized operator norm $\|\omega\|_\varepsilon$ on $B(0, \varepsilon)^k$ (`def:cochain`). -/
noncomputable def localizedCochainNorm {k : ℕ} (ε : ℝ)
    (ω : (Fin k → QuatVec ι) → QuatVec ι) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin k → QuatVec ι,
    (∀ i, x i ∈ Metric.ball 0 ε ∧ x i ≠ 0) ∧ r = ‖ω x‖ / ∏ i, ‖x i‖}

theorem localizedCochainNorm_def {k : ℕ} (ε : ℝ)
    (ω : (Fin k → QuatVec ι) → QuatVec ι) :
    localizedCochainNorm ε ω =
      sSup {r : ℝ | ∃ x : Fin k → QuatVec ι,
        (∀ i, x i ∈ Metric.ball 0 ε ∧ x i ≠ 0) ∧ r = ‖ω x‖ / ∏ i, ‖x i‖} :=
  rfl

/-- Exact localized norm equality under componentwise conjugation (`cor:homotopy_transfer`). -/
@[simp]
theorem localizedCochainNorm_conjCochain {k : ℕ} (ε : ℝ)
    (ω : (Fin k → QuatVec ι) → QuatVec ι) :
    localizedCochainNorm ε (conjCochain ω) = localizedCochainNorm ε ω := by
  unfold localizedCochainNorm
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i ↦ phiConj ι (x i), fun i ↦ ?_, ?_⟩
    · refine ⟨?_, fun h0 ↦ (hx i).2 ((phiConj ι).injective (by simpa using h0))⟩
      simpa [Metric.mem_ball, dist_zero_right, norm_phiConj] using (hx i).1
    · simp [conjCochain_apply]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ phiConj ι (u i), fun i ↦ ?_, ?_⟩
    · refine ⟨?_, fun h0 ↦ (hu i).2 ((phiConj ι).injective (by simpa using h0))⟩
      simpa [Metric.mem_ball, dist_zero_right, norm_phiConj] using (hu i).1
    · simp [conjCochain_apply]

/-- `cor:homotopy_transfer` (part 1): transfer of the localized norm bound
$\|\Omega^L\|_\varepsilon = \|\Omega\|_\varepsilon \le 4 C_2 \varepsilon$ for bilinear
corrections $\Omega^L(x, y) := \Phi_{\mathrm{conj}}(\Omega(\Phi_{\mathrm{conj}}(x),
\Phi_{\mathrm{conj}}(y)))$. -/
theorem homotopy_transfer_bilinear (ε C₂ : ℝ) (Ω : QuatVec ι → QuatVec ι → QuatVec ι)
    (hΩ : localizedCochainNorm ε (fun x : Fin 2 → QuatVec ι ↦ Ω (x 0) (x 1)) ≤ 4 * C₂ * ε) :
    localizedCochainNorm ε
      (fun x : Fin 2 → QuatVec ι ↦ phiConj ι (Ω (phiConj ι (x 0)) (phiConj ι (x 1)))) ≤
      4 * C₂ * ε := by
  have h_eq :
      (fun x : Fin 2 → QuatVec ι ↦ phiConj ι (Ω (phiConj ι (x 0)) (phiConj ι (x 1)))) =
        conjCochain (fun x : Fin 2 → QuatVec ι ↦ Ω (x 0) (x 1)) := by
    funext x
    ext i : 1
    simp [conjCochain_apply]
  rw [h_eq, localizedCochainNorm_conjCochain]
  exact hΩ

/-- Induced localized cochain operator norm
$\|T\|_{k_1 \to k_2,\varepsilon} := \sup_{\|\psi\|_\varepsilon = 1} \|T\psi\|_\varepsilon$
(`cor:homotopy_transfer`). -/
noncomputable def localizedOpNorm {k₁ k₂ : ℕ} (ε : ℝ)
    (T : ((Fin k₁ → QuatVec ι) → QuatVec ι) → ((Fin k₂ → QuatVec ι) → QuatVec ι)) : ℝ :=
  sSup {r : ℝ | ∃ ψ : (Fin k₁ → QuatVec ι) → QuatVec ι,
    localizedCochainNorm ε ψ = 1 ∧ r = localizedCochainNorm ε (T ψ)}

theorem localizedOpNorm_def {k₁ k₂ : ℕ} (ε : ℝ)
    (T : ((Fin k₁ → QuatVec ι) → QuatVec ι) → ((Fin k₂ → QuatVec ι) → QuatVec ι)) :
    localizedOpNorm ε T =
      sSup {r : ℝ | ∃ ψ : (Fin k₁ → QuatVec ι) → QuatVec ι,
        localizedCochainNorm ε ψ = 1 ∧ r = localizedCochainNorm ε (T ψ)} :=
  rfl

/-- `cor:homotopy_transfer` (part 2, operator norm identity): exact equality of induced
$k_1 \to k_2$ cochain operator norms $\|T^L\|_{k_1 \to k_2} = \|T\|_{k_1 \to k_2}$
(in particular $\|T^L\|_{3 \to 2} = \|T\|_{3 \to 2}$). -/
@[simp]
theorem localizedOpNorm_conj {k₁ k₂ : ℕ} (ε : ℝ)
    (T : ((Fin k₁ → QuatVec ι) → QuatVec ι) → ((Fin k₂ → QuatVec ι) → QuatVec ι)) :
    localizedOpNorm ε (fun ψ ↦ conjCochain (T (conjCochain ψ))) = localizedOpNorm ε T := by
  unfold localizedOpNorm
  congr 1
  ext r
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨conjCochain ψ, ?_, ?_⟩
    · simpa [localizedCochainNorm_conjCochain] using hψ
    · simp [localizedCochainNorm_conjCochain]
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨conjCochain φ, ?_, ?_⟩
    · simpa [localizedCochainNorm_conjCochain] using hφ
    · simp [localizedCochainNorm_conjCochain, conjCochain_conjCochain]

theorem localizedOpNorm_le_of_bound {k₁ k₂ : ℕ} {ε C : ℝ} (hC : 0 ≤ C)
    (T : ((Fin k₁ → QuatVec ι) → QuatVec ι) → ((Fin k₂ → QuatVec ι) → QuatVec ι))
    (hT : ∀ ψ, localizedCochainNorm ε (T ψ) ≤ C * localizedCochainNorm ε ψ) :
    localizedOpNorm ε T ≤ C := by
  by_cases hne : {r : ℝ | ∃ ψ : (Fin k₁ → QuatVec ι) → QuatVec ι,
      localizedCochainNorm ε ψ = 1 ∧ r = localizedCochainNorm ε (T ψ)}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨ψ, hψ, rfl⟩
    simpa [hψ] using hT ψ
  · rw [localizedOpNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- `cor:homotopy_transfer` (part 2, pointwise and induced $3 \to 2$ transfer):
$\|T^L \psi\|_\varepsilon \le (\varepsilon / 3)\,\|\psi\|_\varepsilon$ and
$\|T^L\|_{3 \to 2} = \|T\|_{3 \to 2} \le \varepsilon / 3$ for $\varepsilon \ge 0$. -/
theorem homotopy_transfer_homotopy (ε : ℝ)
    (T : ((Fin 3 → QuatVec ι) → QuatVec ι) → ((Fin 2 → QuatVec ι) → QuatVec ι))
    (hT : ∀ ψ, localizedCochainNorm ε (T ψ) ≤ (ε / 3) * localizedCochainNorm ε ψ)
    (ψ : (Fin 3 → QuatVec ι) → QuatVec ι) :
    localizedCochainNorm ε (conjCochain (T (conjCochain ψ))) ≤
      (ε / 3) * localizedCochainNorm ε ψ := by
  rw [localizedCochainNorm_conjCochain]
  simpa [localizedCochainNorm_conjCochain] using hT (conjCochain ψ)

theorem homotopy_transfer_opNorm {ε : ℝ} (hε : 0 ≤ ε)
    (T : ((Fin 3 → QuatVec ι) → QuatVec ι) → ((Fin 2 → QuatVec ι) → QuatVec ι))
    (hT : ∀ ψ, localizedCochainNorm ε (T ψ) ≤ (ε / 3) * localizedCochainNorm ε ψ) :
    localizedOpNorm ε (fun ψ ↦ conjCochain (T (conjCochain ψ))) = localizedOpNorm ε T ∧
      localizedOpNorm ε (fun ψ ↦ conjCochain (T (conjCochain ψ))) ≤ ε / 3 := by
  rw [localizedOpNorm_conj]
  exact ⟨rfl, localizedOpNorm_le_of_bound (by linarith) T hT⟩

end OperatorNormTransfer

end Papers.arxiv_2605_28385
