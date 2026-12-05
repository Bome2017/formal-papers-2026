module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.GroverRudolph
public import Papers.arxiv_2601_17930.WorkedExample
public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import Mathlib.Algebra.Order.Round

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stability of the Grover--Rudolph Algorithm Under Imperfect Rotation Angles

Formalization of Section 4 (`sec:stability`) of Falco, Falco-Pomares, and Matthies,
*A Rigorous and Self-Contained Proof of the Grover-Rudolph State Preparation Algorithm*
(`arXiv:2601.17930v2`), using standard Lean axioms.

## Main declarations

- **Parameterized Grover--Rudolph circuit**: `grActiveStageUnitaryOf`, `grStageUnitaryOf`,
  `grStageUnitaryOf_eq_activeEmbed_ucryGate`, `grPrefixCircuitOf`, `grCircuitOf`,
  `grCircuitOf_grAngle`, `grCircuitOf_mem_unitaryGroup`, `grPrefixCircuitOf_mulVec_zeroKet`,
  `grCircuitOf_mulVec_zeroKet`, `grCircuitOf_bornProbMatrix`, `grCircuitOf_bornProb`.
- **Output distributions and PMFs**: `angleWordDist`, `angleWordDist_nonneg`,
  `sum_angleWordDist_eq_one`, `isProbDist_angleWordDist`, `angleDist`, `isProbDist_angleDist`,
  `angleWordPMF`, `anglePMF`, `anglePMF_toReal_eq_bornProb`, `grPMF`,
  `grPMF_toReal_eq_dyadicProb`, `anglePMF_tvDist_eq_angleWordPMF`.
- **Hybrid telescoping and TV bounds**: `abs_cos_sq_sub_cos_sq_le`, `hybridAngles`, `hybridPMF`,
  `hybridPMF_zero`, `hybridPMF_self`, `tvDist_angleWordPMF_succ_eq`,
  `tvDist_angleWordPMF_succ_le_of_lt`, `tvDist_hybridPMF_succ_le`.
- **Main stability results and non-vacuity witness**: `anglePMF_tvDist_le`,
  `gr_angle_stability`, `gr_angle_stability_uniform`, `finite_precision_angles_uniform`,
  `finite_precision_angles_grid`, `gridRound`, `abs_gridRound_sub_le`,
  `finite_precision_angles_gridRound`, `physical_ry_angle_stability`,
  `physical_ry_angle_stability_uniform`, `stability_tentDensity_witness`.

## Source correspondence

- `arXiv:2601.17930v2`, Section 4 (`sec:stability`):
  - Parameterized rotation circuit and `R(θ) = RY(2θ)` correspondence:
    `grCircuitOf`, `grStageUnitaryOf_eq_activeEmbed_ucryGate`, `grCircuitOf_bornProbMatrix`.
  - Total variation distance stability (`thm:gr_angle_stability`):
    `gr_angle_stability`, `gr_angle_stability_uniform`.
  - Finite-precision and uniform grid rounding (`cor:finite_precision_angles`):
    `finite_precision_angles_uniform`, `finite_precision_angles_grid`, `gridRound`,
    `finite_precision_angles_gridRound`.
  - Physical `RY`-angle perturbation bounds (`rem:physical_RY_angles`):
    `physical_ry_angle_stability`, `physical_ry_angle_stability_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Function Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Parameterized Grover--Rudolph Circuit -/

section ParameterizedCircuit

private theorem angle_cast (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {m k : ℕ} (h : k = m)
    (w : Fin m → Fin 2) :
    θ (w ∘ Fin.cast h) = θ w := by
  subst h
  rfl

/-- Active $j$-qubit stage unitary $U_j^{\mathrm{(act)}}(\Theta) \in \mathrm{U}(2^j)$ for an
arbitrary angle family `θ`: at $j = 1$ it is `singleQubitMat (rotMat (θ 0))`, and at
$j = m + 2 \ge 2$ it is
$\prod_{w \in \mathbb{Z}_2^{j-1}} \mathrm{CC}_w^{(1)}(\mathrm{R}(\theta_w))$. -/
noncomputable def grActiveStageUnitaryOf (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    (j : ℕ) → QubitMatrix j
  | 0 => 1
  | 1 => singleQubitMat (rotMat (θ (0 : Fin 0 → Fin 2)))
  | m + 2 =>
    Finset.univ.noncommProd
      (fun w : Fin (m + 1) → Fin 2 ↦
        controlledGate (0 : Fin (m + 2)) w (rotMat (θ w)))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (θ w)) Finset.univ)

/-- Definitional equation for `grActiveStageUnitaryOf` at $j = 0$. -/
@[simp]
theorem grActiveStageUnitaryOf_zero (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    grActiveStageUnitaryOf θ 0 = 1 := rfl

/-- Definitional equation for `grActiveStageUnitaryOf` at $j = 1$. -/
theorem grActiveStageUnitaryOf_one (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    grActiveStageUnitaryOf θ 1 = singleQubitMat (rotMat (θ (0 : Fin 0 → Fin 2))) := rfl

/-- Definitional equation for `grActiveStageUnitaryOf` at $j = m + 2 \ge 2$. -/
theorem grActiveStageUnitaryOf_add_two (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (m : ℕ) :
    grActiveStageUnitaryOf θ (m + 2) =
      Finset.univ.noncommProd
        (fun w : Fin (m + 1) → Fin 2 ↦
          controlledGate (0 : Fin (m + 2)) w (rotMat (θ w)))
        (pairwise_commute_controlledGate (0 : Fin (m + 2))
          (fun w ↦ rotMat (θ w)) Finset.univ) := rfl

/-- Branch-diagonal characterization of `grActiveStageUnitaryOf θ (m + 1)` for every $m \ge 0$. -/
theorem grActiveStageUnitaryOf_eq_branchOp (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (m : ℕ) :
    grActiveStageUnitaryOf θ (m + 1) =
      branchOp (fun w : Fin m → Fin 2 ↦ rotMat (θ w)) := by
  cases m with
  | zero =>
    rw [grActiveStageUnitaryOf_one]
    ext x y
    rw [singleQubitMat_apply, branchOp_apply]
    have hctrl : controlBits (0 : Fin 1) x = controlBits (0 : Fin 1) y :=
      funext fun i ↦ absurd i.isLt (by omega)
    have hw : controlBits (0 : Fin 1) x = (0 : Fin 0 → Fin 2) :=
      funext fun i ↦ absurd i.isLt (by omega)
    rw [ite_eq_left hctrl, hw]
  | succ m =>
    rw [grActiveStageUnitaryOf_add_two]
    exact univ_prod_controlledGate_zero_eq_branchOp
      (fun w : Fin (m + 1) → Fin 2 ↦ rotMat (θ w))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (θ w)) Finset.univ)

/-- Branch-diagonal characterization of `grActiveStageUnitaryOf θ (m + 1)` in terms of the
standard $R_y(2\theta)$ gate. -/
theorem grActiveStageUnitaryOf_eq_branchOp_ryMat (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (m : ℕ) :
    grActiveStageUnitaryOf θ (m + 1) =
      branchOp (fun w : Fin m → Fin 2 ↦ ryMat (2 * θ w)) := by
  rw [grActiveStageUnitaryOf_eq_branchOp]
  congr 1
  funext w
  exact rotMat_eq_ryMat (θ w)

/-- Every active stage unitary `grActiveStageUnitaryOf θ j` is unitary in $\mathrm{U}(2^j)$. -/
theorem grActiveStageUnitaryOf_mem_unitaryGroup (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (j : ℕ) :
    grActiveStageUnitaryOf θ j ∈ Matrix.unitaryGroup (Fin j → Fin 2) ℂ := by
  rcases j with _ | _ | m
  · exact one_mem _
  · exact singleQubitMat_mem_unitaryGroup (rotMat_mem_unitaryGroup _)
  · exact univ_prod_controlledGate_mem_unitaryGroup (0 : Fin (m + 2))
      (fun w ↦ rotMat (θ w))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (θ w)) Finset.univ)
      (fun w ↦ rotMat_mem_unitaryGroup _)

/-- Specialization of `grActiveStageUnitaryOf` to `grAngle ϱ` recovers `grActiveStageUnitary`. -/
theorem grActiveStageUnitaryOf_grAngle (ϱ : ℝ → ℝ) (j : ℕ) :
    grActiveStageUnitaryOf (fun {_} ↦ grAngle ϱ) j = grActiveStageUnitary ϱ j := by
  rcases j with _ | _ | m <;> rfl

/-- Full $n$-qubit stage unitary $U_j(\Theta) = I_{2^{n-j}} \otimes U_j^{\mathrm{(act)}}(\Theta)$
for $j \le n$. -/
noncomputable def grStageUnitaryOf (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n j : ℕ) (hj : j ≤ n) :
    QubitMatrix n :=
  activeEmbed n j hj (grActiveStageUnitaryOf θ j)

/-- Definitional expansion of `grStageUnitaryOf`. -/
theorem grStageUnitaryOf_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grStageUnitaryOf θ n j hj = activeEmbed n j hj (grActiveStageUnitaryOf θ j) := rfl

/-- At stage $j = 1$, `grStageUnitaryOf θ n 1 hn` acts as `rotMat (θ 0)` on the last qubit. -/
theorem grStageUnitaryOf_one (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    grStageUnitaryOf θ n 1 hn =
      singleQubitEmbed ⟨n - 1, by omega⟩ (rotMat (θ (0 : Fin 0 → Fin 2))) := by
  rw [grStageUnitaryOf_def, grActiveStageUnitaryOf_one, activeEmbed_singleQubitMat_eq hn]

private theorem monoidHom_map_noncommProd_of {ι A B : Type*} [Monoid A] [Monoid B]
    (φ : A →* B) (s : Finset ι) (f : ι → A)
    (hcomm : (s : Set ι).Pairwise (Commute on f)) :
    φ (s.noncommProd f hcomm) =
      s.noncommProd (φ ∘ f) (fun _ hx _ hy hxy ↦ (hcomm hx hy hxy).map φ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, map_one]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert a s ha ih =>
    have hcomm' : (s : Set ι).Pairwise (Commute on f) :=
      hcomm.mono (Finset.subset_insert a s)
    rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha, map_mul, ih hcomm']
    have h2 := Finset.noncommProd_insert_of_notMem s a (φ ∘ f)
      (fun _ hx _ hy hxy ↦ (hcomm hx hy hxy).map φ) ha
    rw [h2]
    rfl

/-- At stage $j = m + 2 \ge 2$, `grStageUnitaryOf θ n (m + 2) hj` equals the commuting product of
embedded controlled rotations. -/
theorem grStageUnitaryOf_add_two (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {n m : ℕ}
    (hj : m + 2 ≤ n) :
    grStageUnitaryOf θ n (m + 2) hj =
      Finset.univ.noncommProd
        (fun w : Fin (m + 1) → Fin 2 ↦
          activeEmbed n (m + 2) hj (controlledGate (0 : Fin (m + 2)) w (rotMat (θ w))))
        (fun _ _ _ _ hne ↦
          (commute_controlledGate_of_ne (0 : Fin (m + 2)) hne _ _).map
            ({ toFun := activeEmbed n (m + 2) hj
               map_one' := activeEmbed_one n (m + 2) hj
               map_mul' := activeEmbed_mul n (m + 2) hj } :
              QubitMatrix (m + 2) →* QubitMatrix n)) := by
  rw [grStageUnitaryOf_def, grActiveStageUnitaryOf_add_two]
  let φ : QubitMatrix (m + 2) →* QubitMatrix n :=
    { toFun := activeEmbed n (m + 2) hj
      map_one' := activeEmbed_one n (m + 2) hj
      map_mul' := activeEmbed_mul n (m + 2) hj }
  exact monoidHom_map_noncommProd_of φ Finset.univ
    (fun w ↦ controlledGate (0 : Fin (m + 2)) w (rotMat (θ w)))
    (pairwise_commute_controlledGate (0 : Fin (m + 2))
      (fun w ↦ rotMat (θ w)) Finset.univ)

/-- Branch-diagonal active-embedding form of `grStageUnitaryOf θ n (m + 1) hj`. -/
theorem grStageUnitaryOf_eq_activeEmbed_branchOp (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    {n m : ℕ} (hj : m + 1 ≤ n) :
    grStageUnitaryOf θ n (m + 1) hj =
      activeEmbed n (m + 1) hj (branchOp (fun w : Fin m → Fin 2 ↦ rotMat (θ w))) := by
  rw [grStageUnitaryOf_def, grActiveStageUnitaryOf_eq_branchOp]

/-- Uniformly controlled $R_y$-gate form of `grStageUnitaryOf θ n (m + 1) hj`, matching
$R(\theta) = R_y(2\theta)$. -/
theorem grStageUnitaryOf_eq_activeEmbed_ucryGate (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    {n m : ℕ} (hj : m + 1 ≤ n) :
    grStageUnitaryOf θ n (m + 1) hj =
      activeEmbed n (m + 1) hj (branchOp (fun w : Fin m → Fin 2 ↦ ryMat (2 * θ w))) := by
  rw [grStageUnitaryOf_def, grActiveStageUnitaryOf_eq_branchOp_ryMat]

/-- Every full-register stage unitary `grStageUnitaryOf θ n j hj` is unitary in
$\mathrm{U}(2^n)$. -/
theorem grStageUnitaryOf_mem_unitaryGroup (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n j : ℕ) (hj : j ≤ n) :
    grStageUnitaryOf θ n j hj ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  activeEmbed_mem_unitaryGroup n j hj (grActiveStageUnitaryOf_mem_unitaryGroup θ j)

/-- Specialization of `grStageUnitaryOf` to `grAngle ϱ` recovers `grStageUnitary`. -/
theorem grStageUnitaryOf_grAngle (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grStageUnitaryOf (fun {_} ↦ grAngle ϱ) n j hj = grStageUnitary ϱ n j hj := by
  rw [grStageUnitaryOf_def, grStageUnitary_def, grActiveStageUnitaryOf_grAngle]

/-- Partial Grover--Rudolph prefix circuit $U_j(\Theta) \cdots U_1(\Theta) \in \mathrm{U}(2^n)$
for an arbitrary angle family `θ`. -/
noncomputable def grPrefixCircuitOf (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    (j : ℕ) → j ≤ n → QubitMatrix n
  | 0, _ => 1
  | j + 1, hj => grStageUnitaryOf θ n (j + 1) hj * grPrefixCircuitOf θ n j (Nat.le_of_succ_le hj)

/-- At $j = 0$, `grPrefixCircuitOf θ n 0 h0` is the identity matrix. -/
@[simp]
theorem grPrefixCircuitOf_zero (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (h0 : 0 ≤ n := Nat.zero_le n) :
    grPrefixCircuitOf θ n 0 h0 = 1 := rfl

/-- Step recurrence for `grPrefixCircuitOf`. -/
theorem grPrefixCircuitOf_succ (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n j : ℕ)
    (hj : j + 1 ≤ n) :
    grPrefixCircuitOf θ n (j + 1) hj =
      grStageUnitaryOf θ n (j + 1) hj * grPrefixCircuitOf θ n j (Nat.le_of_succ_le hj) := rfl

/-- Full $n$-qubit parameterized Grover--Rudolph circuit
$U(\Theta) = U_n(\Theta) \cdots U_1(\Theta)$. -/
noncomputable def grCircuitOf (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) : QubitMatrix n :=
  grPrefixCircuitOf θ n n le_rfl

/-- Definitional expansion of `grCircuitOf`. -/
theorem grCircuitOf_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    grCircuitOf θ n = grPrefixCircuitOf θ n n le_rfl := rfl

/-- Every prefix circuit `grPrefixCircuitOf θ n j hj` is unitary in $\mathrm{U}(2^n)$. -/
theorem grPrefixCircuitOf_mem_unitaryGroup (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n j : ℕ) (hj : j ≤ n) :
    grPrefixCircuitOf θ n j hj ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    rw [grPrefixCircuitOf_succ]
    exact mul_mem (grStageUnitaryOf_mem_unitaryGroup θ n (j + 1) hj) (ih (Nat.le_of_succ_le hj))

/-- The full parameterized circuit `grCircuitOf θ n` is unitary in $\mathrm{U}(2^n)$. -/
theorem grCircuitOf_mem_unitaryGroup (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    grCircuitOf θ n ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  grPrefixCircuitOf_mem_unitaryGroup θ n n le_rfl

/-- Specialization of `grPrefixCircuitOf` to `grAngle ϱ` recovers `grPrefixCircuit`. -/
theorem grPrefixCircuitOf_grAngle (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grPrefixCircuitOf (fun {_} ↦ grAngle ϱ) n j hj = grPrefixCircuit ϱ n j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [grPrefixCircuitOf_succ, grPrefixCircuit_succ, grStageUnitaryOf_grAngle,
      ih (Nat.le_of_succ_le hj)]

/-- Specialization of `grCircuitOf` to `grAngle ϱ` recovers `grCircuit`. -/
theorem grCircuitOf_grAngle (ϱ : ℝ → ℝ) (n : ℕ) :
    grCircuitOf (fun {_} ↦ grAngle ϱ) n = grCircuit ϱ n :=
  grPrefixCircuitOf_grAngle ϱ n n le_rfl

private theorem activeEmbed_branchOp_mulVec_of {n m : ℕ} (hm : m + 1 ≤ n)
    (F : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin n → Fin 2) → ℂ) (x : Fin n → Fin 2) :
    (activeEmbed n (m + 1) hm (branchOp F) *ᵥ v) x =
      ∑ b : Fin 2,
        F (suffixWord x (n - (m + 1) + 1) (by omega) ∘ Fin.cast (by omega))
          (x ⟨n - (m + 1), by omega⟩) b *
          v (Function.update x ⟨n - (m + 1), by omega⟩ b) := by
  classical
  let ℓ : Fin n := ⟨n - (m + 1), by omega⟩
  let s : Finset (Fin n → Fin 2) := Finset.univ.image (fun b : Fin 2 ↦ Function.update x ℓ b)
  rw [Matrix.mulVec, dotProduct]
  have hzero : ∀ y : Fin n → Fin 2, y ∉ s →
      activeEmbed n (m + 1) hm (branchOp F) x y * v y = 0 := by
    intro y hy
    rw [activeEmbed_apply]
    by_cases hpre : ∀ i : Fin n, i.1 < n - (m + 1) → x i = y i
    · rw [ite_eq_left hpre, branchOp_apply]
      by_cases hctrl :
          controlBits (0 : Fin (m + 1)) (fun k : Fin (m + 1) ↦ x ⟨n - (m + 1) + k.1, by omega⟩) =
            controlBits (0 : Fin (m + 1)) (fun k : Fin (m + 1) ↦ y ⟨n - (m + 1) + k.1, by omega⟩)
      · exfalso
        apply hy
        refine Finset.mem_image.mpr ⟨y ℓ, Finset.mem_univ _, ?_⟩
        funext i
        rcases lt_trichotomy i.1 (n - (m + 1)) with hlt | heq | hgt
        · rw [Function.update_of_ne
            (fun hi ↦ by have := congrArg Fin.val hi; dsimp [ℓ] at this; omega)]
          exact hpre i hlt
        · have hi : i = ℓ := Fin.ext heq
          rw [hi, Function.update_self]
        · have hi_ne : i ≠ ℓ := fun hi ↦ by have := congrArg Fin.val hi; dsimp [ℓ] at this; omega
          rw [Function.update_of_ne hi_ne]
          let r : Fin ((m + 1) - 1) := ⟨i.1 - (n - (m + 1) + 1), by omega⟩
          have hr := congrFun hctrl r
          have hoth : otherQubit (0 : Fin (m + 1)) r = ⟨r.1 + 1, by omega⟩ :=
            otherQubit_zero (Nat.succ_pos m) r
          rw [controlBits_apply, controlBits_apply, hoth] at hr
          have hx_eq : (⟨n - (m + 1) + (r.1 + 1), by omega⟩ : Fin n) = i := by
            ext; dsimp [r]; omega
          rw [hx_eq] at hr
          exact hr
      · rw [ite_eq_right hctrl, zero_mul]
    · rw [ite_eq_right hpre, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun y _ hy ↦ hzero y hy), Finset.sum_image]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [activeEmbed_apply, ite_eq_left]
    · rw [branchOp_apply, ite_eq_left]
      · have hctrl_eq :
            controlBits (0 : Fin (m + 1))
                (fun k : Fin (m + 1) ↦ x ⟨n - (m + 1) + k.1, by omega⟩) =
              suffixWord x (n - (m + 1) + 1) (by omega) ∘ Fin.cast (by omega) := by
          funext r
          have hoth : otherQubit (0 : Fin (m + 1)) r = ⟨r.1 + 1, by omega⟩ :=
            otherQubit_zero (Nat.succ_pos m) r
          rw [controlBits_apply, hoth, Function.comp_apply, suffixWord_apply]
          exact congrArg x (Fin.ext (by dsimp only [Fin.cast]; omega))
        have hx0 : (⟨n - (m + 1) + (0 : Fin (m + 1)).1, by omega⟩ : Fin n) = ℓ := by
          ext; dsimp [ℓ]
        rw [hctrl_eq, hx0, Function.update_self]
      · ext r
        have hoth : otherQubit (0 : Fin (m + 1)) r = ⟨r.1 + 1, by omega⟩ :=
          otherQubit_zero (Nat.succ_pos m) r
        rw [controlBits_apply, controlBits_apply, hoth]
        have hne : (⟨n - (m + 1) + (r.1 + 1), by omega⟩ : Fin n) ≠ ℓ := by
          intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
        rw [Function.update_of_ne hne]
    · intro i hi
      have hne : i ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; dsimp [ℓ] at this; omega
      rw [Function.update_of_ne hne]
  · intro b₁ _ b₂ _ h
    simpa using congrFun h ℓ

/-- Inductive amplitude coordinate formula for `grPrefixCircuitOf θ n j hj` applied to `zeroKet n`.
-/
theorem grPrefixCircuitOf_mulVec_zeroKet (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n j : ℕ) (hj : j ≤ n) (z : Fin n → Fin 2) :
    (grPrefixCircuitOf θ n j hj *ᵥ (zeroKet n).ofLp) z =
      if ∀ i : Fin n, i.1 < n - j → z i = 0 then
        ∏ k : Fin j,
          (trigBit (z ⟨(n - j) + k.1, by omega⟩)
            (θ (suffixWord z ((n - j) + k.1 + 1) (by omega))) : ℂ)
      else 0 := by
  induction j generalizing z with
  | zero =>
    rw [grPrefixCircuitOf_zero, Matrix.one_mulVec, zeroKet_apply]
    by_cases hz : z = 0
    · subst hz
      simp
    · have hnot : ¬ (∀ i : Fin n, i.1 < n - 0 → z i = 0) := by
        intro h
        apply hz
        funext i
        exact h i (by omega)
      rw [ite_eq_right hz, ite_eq_right hnot]
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    rw [grPrefixCircuitOf_succ, ← Matrix.mulVec_mulVec, grStageUnitaryOf_def,
      grActiveStageUnitaryOf_eq_branchOp, activeEmbed_branchOp_mulVec_of hj]
    let ℓ : Fin n := ⟨n - (j + 1), by omega⟩
    have hsplit_iff :
        (∀ i : Fin n, i.1 < n - (j + 1) → z i = 0) ↔
          ∀ i : Fin n, i.1 < n - j → Function.update z ℓ 0 i = 0 := by
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · rcases eq_or_ne i ℓ with rfl | hne
        · exact Function.update_self ℓ 0 z
        · rw [Function.update_of_ne hne]
          exact h i (by have : i.1 ≠ n - (j + 1) := fun heq ↦ hne (Fin.ext heq); omega)
      · have hne : i ≠ ℓ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [ℓ] at this; omega
        simpa [Function.update_of_ne hne] using h i (by omega)
    have hnot1 : ¬ (∀ i : Fin n, i.1 < n - j → Function.update z ℓ 1 i = 0) := by
      intro h
      have h1 := h ℓ (by dsimp [ℓ]; omega)
      rw [Function.update_self] at h1
      exact absurd h1 (by decide)
    rw [Fin.sum_univ_two, ih hj' (Function.update z ℓ 0), ih hj' (Function.update z ℓ 1),
      ite_eq_right hnot1, mul_zero, add_zero]
    by_cases hz : ∀ i : Fin n, i.1 < n - (j + 1) → z i = 0
    · rw [ite_eq_left (hsplit_iff.mp hz), ite_eq_left hz, Fin.prod_univ_succ]
      have hbit0 : z ℓ = z ⟨(n - (j + 1)) + (0 : Fin (j + 1)).1, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp [ℓ]))
      have hdim0 : j = n - ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) := by
        simp only [Fin.val_zero]; omega
      have hang0 :
          θ (suffixWord z (n - (j + 1) + 1) (by omega) ∘
              Fin.cast (by omega : j = n - (n - (j + 1) + 1))) =
            θ (suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) (by omega)) := by
        have hsuf :
            suffixWord z (n - (j + 1) + 1) (by omega) ∘
                Fin.cast (by omega : j = n - (n - (j + 1) + 1)) =
              suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) (by omega) ∘
                Fin.cast hdim0 := by
          funext r
          rw [Function.comp_apply, Function.comp_apply, suffixWord_apply, suffixWord_apply]
          exact congrArg z (Fin.ext (by dsimp only [Fin.cast]; omega))
        rw [hsuf, angle_cast θ]
      have hhead :
          rotMat (θ (suffixWord z (n - (j + 1) + 1) (by omega) ∘
              Fin.cast (by omega : j = n - (n - (j + 1) + 1)))) (z ℓ) 0 =
            (trigBit (z ⟨(n - (j + 1)) + (0 : Fin (j + 1)).1, by omega⟩)
              (θ (suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1)
                (by omega))) : ℂ) := by
        rw [rotMat_apply_zero_eq_trigBit, hbit0, hang0]
      have htail :
          (∏ k : Fin j,
            (trigBit (Function.update z ℓ 0 ⟨(n - j) + k.1, by omega⟩)
              (θ (suffixWord (Function.update z ℓ 0) ((n - j) + k.1 + 1)
                (by omega))) : ℂ)) =
            ∏ k : Fin j,
              (trigBit (z ⟨(n - (j + 1)) + k.succ.1, by omega⟩)
                (θ (suffixWord z ((n - (j + 1)) + k.succ.1 + 1) (by omega))) : ℂ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hidx_eq : (⟨(n - j) + k.1, by omega⟩ : Fin n) =
            ⟨(n - (j + 1)) + k.succ.1, by omega⟩ := by
          ext; dsimp; omega
        have hne : (⟨(n - j) + k.1, by omega⟩ : Fin n) ≠ ℓ := by
          intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
        rw [Function.update_of_ne hne, hidx_eq]
        have hdim_k : n - ((n - j) + k.1 + 1) = n - ((n - (j + 1)) + k.succ.1 + 1) := by
          simp only [Fin.val_succ]; omega
        have hsuf_eq :
            suffixWord (Function.update z ℓ 0) ((n - j) + k.1 + 1) (by omega) =
              suffixWord z ((n - (j + 1)) + k.succ.1 + 1) (by omega) ∘
                Fin.cast hdim_k := by
          funext r
          simp only [Function.comp_apply, suffixWord_apply]
          have hne_r : (⟨(n - j) + k.1 + 1 + r.1, by omega⟩ : Fin n) ≠ ℓ := by
            intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
          rw [Function.update_of_ne hne_r]
          exact congrArg z (Fin.ext (by dsimp only [Fin.cast]; omega))
        rw [hsuf_eq, angle_cast θ]
      rw [hhead, htail]
    · rw [ite_eq_right (mt hsplit_iff.mpr hz), ite_eq_right hz, mul_zero]

/-- Full-circuit output amplitudes for `grCircuitOf θ n` applied to `zeroKet n`. -/
theorem grCircuitOf_mulVec_zeroKet (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (z : Fin n → Fin 2) :
    (grCircuitOf θ n *ᵥ (zeroKet n).ofLp) z =
      ∏ i : Fin n,
        (trigBit (z i) (θ (suffixWord z (i.1 + 1) i.isLt)) : ℂ) := by
  rw [grCircuitOf_def, grPrefixCircuitOf_mulVec_zeroKet θ n n le_rfl z,
    ite_eq_left (fun i hi ↦ absurd hi (by omega))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hidx : (⟨n - n + i.1, by omega⟩ : Fin n) = i := by
    ext; simp
  have hsuf : suffixWord z (n - n + i.1 + 1) (by omega) =
      suffixWord z (i.1 + 1) i.isLt ∘
        Fin.cast (by rw [Nat.sub_self, zero_add] : n - (n - n + i.1 + 1) = n - (i.1 + 1)) := by
    ext r
    rw [Function.comp_apply, suffixWord_apply, suffixWord_apply]
    congr 1; ext; simp
  rw [hidx, hsuf, angle_cast θ]

private theorem grCircuitOf_apply_zero_norm_sq (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (z : Fin n → Fin 2) :
    ‖grCircuitOf θ n z 0‖ ^ 2 =
      ∏ i : Fin n, trigBit (z i) (θ (suffixWord z (i.1 + 1) i.isLt)) ^ 2 := by
  have hzero : (zeroKet n).ofLp = fun w : Fin n → Fin 2 ↦ if w = 0 then (1 : ℂ) else 0 := by
    ext w; rw [zeroKet_apply]
  have hentry : grCircuitOf θ n z 0 = (grCircuitOf θ n *ᵥ (zeroKet n).ofLp) z := by
    rw [Matrix.mulVec, dotProduct, hzero]
    simp
  rw [hentry, grCircuitOf_mulVec_zeroKet, ← Complex.ofReal_prod, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Finset.prod_pow]

/-- Born-rule measurement probability for the parameterized Grover--Rudolph circuit
`grCircuitOf θ n` at computational basis index `k : Fin (2 ^ n)`. -/
theorem grCircuitOf_bornProbMatrix (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (k : Fin (2 ^ n)) :
    Matrix.bornProb (grCircuitOf θ n * initialDensity n * (grCircuitOf θ n)ᴴ)
        (compProjector (binaryEquiv n k)) =
      ∏ i : Fin n,
        trigBit (binaryEquiv n k i) (θ (suffixWord (binaryEquiv n k) (i.1 + 1) i.isLt)) ^ 2 := by
  rw [bornProb_conj_initialDensity, grCircuitOf_apply_zero_norm_sq]

/-- Hilbert-space Born-rule probability on `QuantumInformation.QubitSpace n` for
`grCircuitOf θ n`. -/
theorem grCircuitOf_bornProb (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (k : Fin (2 ^ n)) :
    QuantumInformation.bornProb
        (qubitSpaceEquiv n (Matrix.toEuclideanLin (grCircuitOf θ n) (zeroKet n)))
        (qubitIndexEquiv n (binaryEquiv n k)) =
      ∏ i : Fin n,
        trigBit (binaryEquiv n k i) (θ (suffixWord (binaryEquiv n k) (i.1 + 1) i.isLt)) ^ 2 := by
  rw [bornProb_qubitSpaceEquiv_toEuclideanLin_zeroKet, grCircuitOf_bornProbMatrix]

end ParameterizedCircuit

/-! ### 2. Output Probability Distributions and PMF Carriers -/

section OutputDistributions

/-- Output probability weight $p_{\mathbf{z}}(\Theta) := \prod_{i=0}^{n-1}
\mathsf{T}_{z_i}(\theta_{\mathrm{suffix}(z, i+1)})^2$ on binary words `Fin n → Fin 2`. -/
noncomputable def angleWordDist (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (z : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n, trigBit (z i) (θ (suffixWord z (i.1 + 1) i.isLt)) ^ 2

/-- Definitional expansion of `angleWordDist`. -/
theorem angleWordDist_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (z : Fin n → Fin 2) :
    angleWordDist θ n z =
      ∏ i : Fin n, trigBit (z i) (θ (suffixWord z (i.1 + 1) i.isLt)) ^ 2 := rfl

/-- At $n = 0$, `angleWordDist θ 0 z` equals `1`. -/
@[simp]
theorem angleWordDist_zero (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (z : Fin 0 → Fin 2) :
    angleWordDist θ 0 z = 1 := by
  simp [angleWordDist_def]

private theorem suffixWord_cons_zero_of {m : ℕ} (b : Fin 2) (u : Fin m → Fin 2) :
    suffixWord (Fin.cons b u) 1 (by omega) = u := by
  funext k
  rw [suffixWord_apply]
  have hidx : (⟨1 + k.1, by omega⟩ : Fin (m + 1)) = k.succ := by
    ext; simp; omega
  rw [hidx, Fin.cons_succ]

private theorem suffixWord_cons_succ_of {m : ℕ} (b : Fin 2) (u : Fin m → Fin 2) (i : Fin m) :
    suffixWord (Fin.cons b u) (i.succ.1 + 1) i.succ.isLt =
      suffixWord u (i.1 + 1) i.isLt ∘
        Fin.cast (by simp [Fin.val_succ] : (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) := by
  funext k
  rw [Function.comp_apply, suffixWord_apply, suffixWord_apply]
  have hk : i.1 + 1 + (Fin.cast (by simp [Fin.val_succ] :
      (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) k).1 < m := by
    have hlt := k.isLt
    simp [Fin.val_succ] at hlt ⊢
    omega
  have hidx : (⟨i.succ.1 + 1 + k.1, by have := k.isLt; simp [Fin.val_succ] at this ⊢; omega⟩ :
      Fin (m + 1)) =
      (⟨i.1 + 1 + (Fin.cast (by simp [Fin.val_succ] :
        (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) k).1, hk⟩ : Fin m).succ := by
    ext
    simp [Fin.val_succ]
    omega
  rw [hidx, Fin.cons_succ]

/-- One-step factorization of `angleWordDist` on `Fin.cons b w`:
`angleWordDist θ (k + 1) (Fin.cons b w) = trigBit b (θ w) ^ 2 * angleWordDist θ k w`. -/
theorem angleWordDist_cons (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (k : ℕ)
    (b : Fin 2) (w : Fin k → Fin 2) :
    angleWordDist θ (k + 1) (Fin.cons b w) =
      trigBit b (θ w) ^ 2 * angleWordDist θ k w := by
  rw [angleWordDist_def, angleWordDist_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero]
  have h1 : 1 ≤ k + 1 := by omega
  have hhead : suffixWord (Fin.cons b w) 1 h1 = w := suffixWord_cons_zero_of b w
  have htail :
      (∏ i : Fin k,
        trigBit (w i) (θ (suffixWord (Fin.cons b w) (i.succ.1 + 1) i.succ.isLt)) ^ 2) =
        ∏ i : Fin k, trigBit (w i) (θ (suffixWord w (i.1 + 1) i.isLt)) ^ 2 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [suffixWord_cons_succ_of b w i, angle_cast θ]
  rw [hhead, htail]

/-- Congruence of `angleWordDist θ n` depending only on angles at depth `m < n`. -/
theorem angleWordDist_congr {θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ} {n : ℕ}
    (h : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, θ w = θ' w) (z : Fin n → Fin 2) :
    angleWordDist θ n z = angleWordDist θ' n z := by
  rw [angleWordDist_def, angleWordDist_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : n - (i.1 + 1) < n := by have := i.isLt; omega
  rw [h hi (suffixWord z (i.1 + 1) i.isLt)]

/-- Every `angleWordDist θ n z` is nonnegative. -/
theorem angleWordDist_nonneg (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (z : Fin n → Fin 2) :
    0 ≤ angleWordDist θ n z :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

private def wordConsEquiv (k : ℕ) : (Fin k → Fin 2) × Fin 2 ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.2 p.1
  invFun w := (Fin.tail w, w 0)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv w := Fin.cons_self_tail w

private theorem sum_trigBit_sq (x : ℝ) : ∑ b : Fin 2, trigBit b x ^ 2 = 1 := by
  rw [Fin.sum_univ_two, trigBit_zero, trigBit_one]
  exact Real.cos_sq_add_sin_sq x

/-- Total probability mass of `angleWordDist θ n` over `Fin n → Fin 2` equals `1`. -/
theorem sum_angleWordDist_eq_one (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    ∑ z : Fin n → Fin 2, angleWordDist θ n z = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact angleWordDist_zero θ default
  | succ k ih =>
    rw [← Fintype.sum_equiv (wordConsEquiv k)
      (fun p ↦ angleWordDist θ (k + 1) (Fin.cons p.2 p.1)) (angleWordDist θ (k + 1))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin k → Fin 2,
        (∑ b : Fin 2, angleWordDist θ (k + 1) (Fin.cons b w)) = angleWordDist θ k w := by
      intro w
      simp_rw [angleWordDist_cons, ← Finset.sum_mul, sum_trigBit_sq, one_mul]
    simp_rw [hinner]
    exact ih

/-- `angleWordDist θ n` is a valid probability distribution on `Fin n → Fin 2`. -/
theorem isProbDist_angleWordDist (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    ProbabilityTheory.IsProbDist (angleWordDist θ n) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨angleWordDist_nonneg θ n, sum_angleWordDist_eq_one θ n⟩

/-- Computational-basis probability distribution on `Fin (2 ^ n)` induced by angle family `θ`. -/
noncomputable def angleDist (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) : ℝ :=
  angleWordDist θ n (binaryEquiv n k)

/-- Definitional expansion of `angleDist`. -/
theorem angleDist_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    angleDist θ n k = angleWordDist θ n (binaryEquiv n k) := rfl

/-- `angleDist θ n` is a valid probability distribution on `Fin (2 ^ n)`. -/
theorem isProbDist_angleDist (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    ProbabilityTheory.IsProbDist (angleDist θ n) :=
  (ProbabilityTheory.isProbDist_comp_equiv_iff (binaryEquiv n)).mpr
    (isProbDist_angleWordDist θ n)

/-- Probability mass function on `Fin n → Fin 2` associated to `angleWordDist θ n`. -/
noncomputable def angleWordPMF (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    PMF (Fin n → Fin 2) :=
  (isProbDist_angleWordDist θ n).toPMF

/-- Definitional expansion of `angleWordPMF`. -/
theorem angleWordPMF_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    angleWordPMF θ n = (isProbDist_angleWordDist θ n).toPMF := rfl

/-- Pointwise evaluation of `angleWordPMF θ n`. -/
@[simp, grind =]
theorem angleWordPMF_apply (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (z : Fin n → Fin 2) :
    angleWordPMF θ n z = ENNReal.ofReal (angleWordDist θ n z) := rfl

/-- Real-valued coordinate evaluation of `angleWordPMF θ n`. -/
@[grind =]
theorem angleWordPMF_toReal_apply (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (z : Fin n → Fin 2) :
    (angleWordPMF θ n z).toReal = angleWordDist θ n z :=
  (isProbDist_angleWordDist θ n).toReal_toPMF_apply z

/-- Congruence of `angleWordPMF θ n` when two angle families agree on all words of length `< n`. -/
theorem angleWordPMF_congr {θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ} {n : ℕ}
    (h : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, θ w = θ' w) :
    angleWordPMF θ n = angleWordPMF θ' n := by
  ext z
  simp only [angleWordPMF_apply, angleWordDist_congr h z]

/-- Probability mass function on `Fin (2 ^ n)` prepared by `grCircuitOf θ n`. -/
noncomputable def anglePMF (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    PMF (Fin (2 ^ n)) :=
  (isProbDist_angleDist θ n).toPMF

/-- Definitional expansion of `anglePMF`. -/
theorem anglePMF_def (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    anglePMF θ n = (isProbDist_angleDist θ n).toPMF := rfl

/-- Pointwise evaluation of `anglePMF θ n`. -/
@[simp, grind =]
theorem anglePMF_apply (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    anglePMF θ n k = ENNReal.ofReal (angleDist θ n k) := rfl

/-- Real-valued coordinate evaluation of `anglePMF θ n`. -/
@[grind =]
theorem anglePMF_toReal_apply (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) :
    (anglePMF θ n k).toReal = angleDist θ n k :=
  (isProbDist_angleDist θ n).toReal_toPMF_apply k

/-- `anglePMF θ n` agrees entrywise with the Born-rule distribution of `grCircuitOf θ n`. -/
theorem anglePMF_toReal_eq_bornProb (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (k : Fin (2 ^ n)) :
    (anglePMF θ n k).toReal =
      Matrix.bornProb (grCircuitOf θ n * initialDensity n * (grCircuitOf θ n)ᴴ)
        (compProjector (binaryEquiv n k)) := by
  rw [anglePMF_toReal_apply, angleDist_def, angleWordDist_def, grCircuitOf_bornProbMatrix]

/-- Exact Grover--Rudolph probability mass function on `Fin (2 ^ n)` for density `ϱ`. -/
noncomputable def grPMF (ϱ : ℝ → ℝ) (n : ℕ) : PMF (Fin (2 ^ n)) :=
  anglePMF (fun {_} ↦ grAngle ϱ) n

/-- Definitional expansion of `grPMF`. -/
theorem grPMF_def (ϱ : ℝ → ℝ) (n : ℕ) :
    grPMF ϱ n = anglePMF (fun {_} ↦ grAngle ϱ) n := rfl

/-- `grPMF ϱ n` agrees entrywise with `dyadicProb ϱ n` for any normalized nonnegative density. -/
theorem grPMF_toReal_eq_dyadicProb {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    (n : ℕ) (k : Fin (2 ^ n)) :
    (grPMF ϱ n k).toReal = dyadicProb ϱ n k := by
  rw [grPMF_def, anglePMF_toReal_apply, angleDist_def, angleWordDist_def,
    ← trig_factorization hϱ_nonneg hϱ_one n k]

/-- `grPMF ϱ n` agrees entrywise with the Born-rule distribution of `grCircuit ϱ n`. -/
theorem grPMF_toReal_eq_bornProb (ϱ : ℝ → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    (grPMF ϱ n k).toReal =
      Matrix.bornProb (grCircuit ϱ n * initialDensity n * (grCircuit ϱ n)ᴴ)
        (compProjector (binaryEquiv n k)) := by
  rw [grPMF_def, anglePMF_toReal_eq_bornProb, grCircuitOf_grAngle]

/-- Total variation distance on `Fin (2 ^ n)` via `anglePMF` equals total variation distance on
binary words `Fin n → Fin 2` via `angleWordPMF`. -/
theorem anglePMF_tvDist_eq_angleWordPMF (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    (anglePMF θ n).tvDist (anglePMF θ' n) = (angleWordPMF θ n).tvDist (angleWordPMF θ' n) := by
  rw [PMF.tvDist_def, PMF.tvDist_def]
  simp_rw [anglePMF_toReal_apply, angleDist_def, angleWordPMF_toReal_apply]
  congr 1
  exact Fintype.sum_equiv (binaryEquiv n)
    (fun k ↦ |angleWordDist θ n (binaryEquiv n k) - angleWordDist θ' n (binaryEquiv n k)|)
    (fun z ↦ |angleWordDist θ n z - angleWordDist θ' n z|)
    (fun _ ↦ rfl)

end OutputDistributions

/-! ### 3. Binary Split Total Variation Bound and Hybrid Telescoping -/

section HybridTelescoping

/-- Trigonometric difference-of-squares identity $\cos^2 a - \cos^2 b = -\sin(a+b)\sin(a-b)$. -/
theorem cos_sq_sub_cos_sq (a b : ℝ) :
    Real.cos a ^ 2 - Real.cos b ^ 2 = -(Real.sin (a + b) * Real.sin (a - b)) := by
  rw [Real.sin_add, Real.sin_sub]
  have h1 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := Real.sin_sq a
  have h2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := Real.sin_sq b
  linear_combination Real.cos b ^ 2 * h1 - Real.cos a ^ 2 * h2

/-- Binary split total variation Lipschitz bound: $|\cos^2 a - \cos^2 b| \le |a - b|$. -/
theorem abs_cos_sq_sub_cos_sq_le (a b : ℝ) :
    |Real.cos a ^ 2 - Real.cos b ^ 2| ≤ |a - b| := by
  rw [cos_sq_sub_cos_sq, abs_neg, abs_mul]
  calc
    |Real.sin (a + b)| * |Real.sin (a - b)| ≤ 1 * |a - b| :=
      mul_le_mul (Real.abs_sin_le_one (a + b)) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

/-- Hybrid angle family using `θ'` at levels `m < s` and `θ` at levels `m ≥ s`. -/
noncomputable def hybridAngles (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (s : ℕ)
    {m : ℕ} (w : Fin m → Fin 2) : ℝ :=
  if m < s then θ' w else θ w

/-- Definitional expansion of `hybridAngles`. -/
theorem hybridAngles_def (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (s : ℕ)
    {m : ℕ} (w : Fin m → Fin 2) :
    hybridAngles θ θ' s w = if m < s then θ' w else θ w := rfl

/-- At `s = 0`, `hybridAngles θ θ' 0` coincides with `θ`. -/
@[simp]
theorem hybridAngles_zero (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    {m : ℕ} (w : Fin m → Fin 2) :
    hybridAngles θ θ' 0 w = θ w := by
  rw [hybridAngles_def, ite_eq_right (Nat.not_lt_zero m)]

/-- At level `m < s`, `hybridAngles θ θ' s` evaluates to `θ'`. -/
theorem hybridAngles_eq_left_of_lt (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {s m : ℕ}
    (hms : m < s) (w : Fin m → Fin 2) :
    hybridAngles θ θ' s w = θ' w := by
  rw [hybridAngles_def, ite_eq_left hms]

/-- At level `s ≤ m`, `hybridAngles θ θ' s` evaluates to `θ`. -/
theorem hybridAngles_eq_right_of_le (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {s m : ℕ}
    (hsm : s ≤ m) (w : Fin m → Fin 2) :
    hybridAngles θ θ' s w = θ w := by
  rw [hybridAngles_def, ite_eq_right (Nat.not_lt.mpr hsm)]

/-- Hybrid distribution $p^{(s)}$ using perturbed angles `θ'` for levels `m < s` and exact
angles `θ` for levels `m ≥ s`. -/
noncomputable def hybridPMF (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n s : ℕ) :
    PMF (Fin n → Fin 2) :=
  angleWordPMF (hybridAngles θ θ' s) n

/-- Definitional expansion of `hybridPMF`. -/
theorem hybridPMF_def (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n s : ℕ) :
    hybridPMF θ θ' n s = angleWordPMF (hybridAngles θ θ' s) n := rfl

/-- At $s = 0$, `hybridPMF θ θ' n 0 = angleWordPMF θ n`. -/
@[simp]
theorem hybridPMF_zero (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    hybridPMF θ θ' n 0 = angleWordPMF θ n :=
  angleWordPMF_congr fun {_} _ w ↦ hybridAngles_zero θ θ' w

/-- At $s = n$, `hybridPMF θ θ' n n = angleWordPMF θ' n`. -/
@[simp]
theorem hybridPMF_self (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    hybridPMF θ θ' n n = angleWordPMF θ' n :=
  angleWordPMF_congr fun hmn w ↦ hybridAngles_eq_left_of_lt θ θ' hmn w

/-- Markov-step total variation preservation: when two angle families agree at depth `k`, the
total variation distance at length `k + 1` equals the total variation distance at length `k`. -/
theorem tvDist_angleWordPMF_succ_eq {θ₁ θ₂ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ} {k : ℕ}
    (h : ∀ w : Fin k → Fin 2, θ₁ w = θ₂ w) :
    (angleWordPMF θ₁ (k + 1)).tvDist (angleWordPMF θ₂ (k + 1)) =
      (angleWordPMF θ₁ k).tvDist (angleWordPMF θ₂ k) := by
  rw [PMF.tvDist_def, PMF.tvDist_def]
  simp_rw [angleWordPMF_toReal_apply]
  congr 1
  rw [← Fintype.sum_equiv (wordConsEquiv k)
    (fun p ↦ |angleWordDist θ₁ (k + 1) (Fin.cons p.2 p.1) -
      angleWordDist θ₂ (k + 1) (Fin.cons p.2 p.1)|)
    (fun z ↦ |angleWordDist θ₁ (k + 1) z - angleWordDist θ₂ (k + 1) z|)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hrow : ∀ b : Fin 2,
      |angleWordDist θ₁ (k + 1) (Fin.cons b w) - angleWordDist θ₂ (k + 1) (Fin.cons b w)| =
        trigBit b (θ₁ w) ^ 2 * |angleWordDist θ₁ k w - angleWordDist θ₂ k w| := by
    intro b
    rw [angleWordDist_cons, angleWordDist_cons, ← h w, ← mul_sub, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
  simp_rw [hrow, ← Finset.sum_mul, sum_trigBit_sq, one_mul]

/-- One-level perturbation bound: when two angle families agree at all levels `m < k`, the total
variation distance at length `k + 1` is bounded by the worst-case level-`k` angular error. -/
theorem tvDist_angleWordPMF_succ_le_of_lt {θ₁ θ₂ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ} {k : ℕ}
    (h : ∀ {m : ℕ}, m < k → ∀ w : Fin m → Fin 2, θ₁ w = θ₂ w) :
    (angleWordPMF θ₁ (k + 1)).tvDist (angleWordPMF θ₂ (k + 1)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun w : Fin k → Fin 2 ↦ |θ₂ w - θ₁ w|) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w : Fin k → Fin 2 ↦ |θ₂ w - θ₁ w|)
  rw [PMF.tvDist_def]
  simp_rw [angleWordPMF_toReal_apply]
  rw [← Fintype.sum_equiv (wordConsEquiv k)
    (fun p ↦ |angleWordDist θ₁ (k + 1) (Fin.cons p.2 p.1) -
      angleWordDist θ₂ (k + 1) (Fin.cons p.2 p.1)|)
    (fun z ↦ |angleWordDist θ₁ (k + 1) z - angleWordDist θ₂ (k + 1) z|)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have hterm : ∀ w : Fin k → Fin 2,
      (1 / 2 : ℝ) * ∑ b : Fin 2,
          |angleWordDist θ₁ (k + 1) (Fin.cons b w) -
            angleWordDist θ₂ (k + 1) (Fin.cons b w)| ≤
        M * angleWordDist θ₁ k w := by
    intro w
    have hcongr : angleWordDist θ₂ k w = angleWordDist θ₁ k w :=
      (angleWordDist_congr h w).symm
    have hbin : ∀ b : Fin 2,
        |angleWordDist θ₁ (k + 1) (Fin.cons b w) -
          angleWordDist θ₂ (k + 1) (Fin.cons b w)| =
          |trigBit b (θ₁ w) ^ 2 - trigBit b (θ₂ w) ^ 2| * angleWordDist θ₁ k w := by
      intro b
      rw [angleWordDist_cons, angleWordDist_cons, hcongr, ← sub_mul, abs_mul,
        abs_of_nonneg (angleWordDist_nonneg θ₁ k w)]
    simp_rw [hbin, Fin.sum_univ_two, trigBit_zero, trigBit_one]
    have hsin : |Real.sin (θ₁ w) ^ 2 - Real.sin (θ₂ w) ^ 2| =
        |Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2| := by
      rw [Real.sin_sq, Real.sin_sq,
        show (1 - Real.cos (θ₁ w) ^ 2) - (1 - Real.cos (θ₂ w) ^ 2) =
          -(Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2) by ring, abs_neg]
    rw [hsin]
    have hhalf :
        (1 / 2 : ℝ) * ((|Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2| * angleWordDist θ₁ k w) +
          (|Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2| * angleWordDist θ₁ k w)) =
          |Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2| * angleWordDist θ₁ k w := by ring
    rw [hhalf]
    have hle : |Real.cos (θ₁ w) ^ 2 - Real.cos (θ₂ w) ^ 2| ≤ M :=
      (abs_cos_sq_sub_cos_sq_le (θ₁ w) (θ₂ w)).trans
        ((by rw [abs_sub_comm] : |θ₁ w - θ₂ w| = |θ₂ w - θ₁ w|) ▸
          Finset.le_sup' (fun u : Fin k → Fin 2 ↦ |θ₂ u - θ₁ u|) (Finset.mem_univ w))
    exact mul_le_mul_of_nonneg_right hle (angleWordDist_nonneg θ₁ k w)
  calc
    ∑ w : Fin k → Fin 2,
        (1 / 2 : ℝ) * ∑ b : Fin 2,
          |angleWordDist θ₁ (k + 1) (Fin.cons b w) -
            angleWordDist θ₂ (k + 1) (Fin.cons b w)| ≤
      ∑ w : Fin k → Fin 2, M * angleWordDist θ₁ k w :=
      Finset.sum_le_sum fun w _ ↦ hterm w
    _ = M * ∑ w : Fin k → Fin 2, angleWordDist θ₁ k w := by rw [← Finset.mul_sum]
    _ = M := by rw [sum_angleWordDist_eq_one θ₁ k, mul_one]

/-- Single hybrid-step bound: for `s < n`,
`(hybridPMF θ θ' n s).tvDist (hybridPMF θ θ' n (s + 1))` is at most the maximum level-`s`
perturbation `sup' |θ' w - θ w|`. -/
theorem tvDist_hybridPMF_succ_le (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {n s : ℕ}
    (hsn : s < n) :
    (hybridPMF θ θ' n s).tvDist (hybridPMF θ θ' n (s + 1)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun w : Fin s → Fin 2 ↦ |θ' w - θ w|) := by
  let θ₁ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := hybridAngles θ θ' s
  let θ₂ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := hybridAngles θ θ' (s + 1)
  have hup : ∀ k : ℕ, s + 1 ≤ k →
      (angleWordPMF θ₁ k).tvDist (angleWordPMF θ₂ k) =
        (angleWordPMF θ₁ (s + 1)).tvDist (angleWordPMF θ₂ (s + 1)) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega]
      have hagree : ∀ w : Fin (s + 1 + d) → Fin 2, θ₁ w = θ₂ w := fun w ↦ by
        dsimp [θ₁, θ₂]
        rw [hybridAngles_eq_right_of_le θ θ' (by omega),
          hybridAngles_eq_right_of_le θ θ' (by omega)]
      rw [tvDist_angleWordPMF_succ_eq hagree, ih (by omega)]
  have hbase :
      (angleWordPMF θ₁ (s + 1)).tvDist (angleWordPMF θ₂ (s + 1)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin s → Fin 2 ↦ |θ' w - θ w|) := by
    have hlt : ∀ {m : ℕ}, m < s → ∀ w : Fin m → Fin 2, θ₁ w = θ₂ w := by
      intro m hms w
      dsimp [θ₁, θ₂]
      rw [hybridAngles_eq_left_of_lt θ θ' hms, hybridAngles_eq_left_of_lt θ θ' (by omega)]
    have hdiff :
        (fun w : Fin s → Fin 2 ↦ |θ₂ w - θ₁ w|) =
          (fun w : Fin s → Fin 2 ↦ |θ' w - θ w|) := by
      funext w
      dsimp [θ₁, θ₂]
      rw [hybridAngles_eq_left_of_lt θ θ' (Nat.lt_succ_self s),
        hybridAngles_eq_right_of_le θ θ' le_rfl]
    simpa [hdiff] using tvDist_angleWordPMF_succ_le_of_lt hlt
  rw [hybridPMF_def, hybridPMF_def, hup n hsn]
  exact hbase

end HybridTelescoping

/-! ### 4. Stability Under Angular Perturbations, Rounding, and Physical RY Angles -/

section StabilityTheorems

private theorem tvDist_telescope_le {α : Type*} [Fintype α] (f : ℕ → PMF α) (n : ℕ) :
    (f 0).tvDist (f n) ≤ ∑ s ∈ Finset.range n, (f s).tvDist (f (s + 1)) := by
  induction n with
  | zero => simp [PMF.tvDist_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (PMF.tvDist_triangle (f 0) (f n) (f (n + 1))).trans (add_le_add ih le_rfl)

/-- General angular-perturbation total variation bound for `anglePMF`:
$\mathrm{TV}(p(\Theta), p(\widetilde{\Theta})) \le \min(1, \sum_{m=0}^{n-1} \max_{w \in
\mathbb{Z}_2^m}
|\widetilde{\theta}_w - \theta_w|)$. -/
theorem anglePMF_tvDist_le (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    (anglePMF θ n).tvDist (anglePMF θ' n) ≤
      min 1 (∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → Fin 2 ↦ |θ' w - θ w|)) := by
  rw [anglePMF_tvDist_eq_angleWordPMF]
  refine le_min (PMF.tvDist_le_one _ _) ?_
  calc
    (angleWordPMF θ n).tvDist (angleWordPMF θ' n)
        = (hybridPMF θ θ' n 0).tvDist (hybridPMF θ θ' n n) := by
          rw [hybridPMF_zero, hybridPMF_self]
    _ ≤ ∑ s ∈ Finset.range n, (hybridPMF θ θ' n s).tvDist (hybridPMF θ θ' n (s + 1)) :=
      tvDist_telescope_le (hybridPMF θ θ' n) n
    _ ≤ ∑ s ∈ Finset.range n,
          Finset.univ.sup' Finset.univ_nonempty (fun w : Fin s → Fin 2 ↦ |θ' w - θ w|) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      exact tvDist_hybridPMF_succ_le θ θ' (Finset.mem_range.mp hs)

/-- Uniform angular-perturbation total variation bound for `anglePMF`. -/
theorem anglePMF_tvDist_uniform (θ θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (η : ℝ)
    (hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - θ w| ≤ η) :
    (anglePMF θ n).tvDist (anglePMF θ' n) ≤ min 1 ((n : ℝ) * η) := by
  refine (anglePMF_tvDist_le θ θ' n).trans (min_le_min le_rfl ?_)
  calc
    ∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → Fin 2 ↦ |θ' w - θ w|) ≤
      ∑ _m ∈ Finset.range n, η := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact Finset.sup'_le _ _ fun w _ ↦ hη (Finset.mem_range.mp hm) w
    _ = (n : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Theorem 4.1 (`thm:gr_angle_stability`): stability of the Grover--Rudolph state preparation
distribution under arbitrary deterministic angular perturbations
$\widetilde{\theta}_{\mathbf{w}} = \theta_{\mathbf{w}} + \varepsilon_{\mathbf{w}}$. -/
theorem gr_angle_stability (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    let ε : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun w ↦ θ' w - grAngle ϱ w
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤
      min 1 (∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → Fin 2 ↦ |ε w|)) :=
  anglePMF_tvDist_le (fun {_} ↦ grAngle ϱ) θ' n

/-- Explicit additive-error formulation of Theorem 4.1 (`thm:gr_angle_stability`) when
`θ' w = grAngle ϱ w + ε w` for all `m < n`. -/
theorem gr_angle_stability_of_add (ϱ : ℝ → ℝ) (θ' ε : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (hε : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, θ' w = grAngle ϱ w + ε w) :
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤
      min 1 (∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → Fin 2 ↦ |ε w|)) := by
  refine (gr_angle_stability ϱ θ' n).trans (min_le_min le_rfl (Finset.sum_le_sum fun m hm ↦ ?_))
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  dsimp
  rw [hε (Finset.mem_range.mp hm) w, add_sub_cancel_left]
  exact Finset.le_sup' (fun u : Fin m → Fin 2 ↦ |ε u|) (Finset.mem_univ w)

/-- Theorem 4.1 (`thm:gr_angle_stability`), uniform error bound: if $|\varepsilon_{\mathbf{w}}|
\le \eta$ for all $0 \le m \le n - 1$, then $\mathrm{TV}(p, \widetilde{p}) \le \min(1, n\eta)$. -/
theorem gr_angle_stability_uniform (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (η : ℝ)
    (hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ η) :
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ min 1 ((n : ℝ) * η) :=
  anglePMF_tvDist_uniform (fun {_} ↦ grAngle ϱ) θ' n η hη

/-- Direct density-matrix / Born-rule statement of Theorem 4.1 comparing the target dyadic
distribution `dyadicProb ϱ n` with the measurement probabilities of `grCircuitOf θ' n`. -/
theorem gr_angle_stability_bornProb {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    (1 / 2 : ℝ) * ∑ k : Fin (2 ^ n),
        |dyadicProb ϱ n k -
          Matrix.bornProb (grCircuitOf θ' n * initialDensity n * (grCircuitOf θ' n)ᴴ)
            (compProjector (binaryEquiv n k))| ≤
      min 1 (∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty
          (fun w : Fin m → Fin 2 ↦ |θ' w - grAngle ϱ w|)) := by
  have htv : (grPMF ϱ n).tvDist (anglePMF θ' n) =
      (1 / 2 : ℝ) * ∑ k : Fin (2 ^ n),
        |dyadicProb ϱ n k -
          Matrix.bornProb (grCircuitOf θ' n * initialDensity n * (grCircuitOf θ' n)ᴴ)
            (compProjector (binaryEquiv n k))| := by
    rw [PMF.tvDist_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [grPMF_toReal_eq_dyadicProb hϱ_nonneg hϱ_one n k, anglePMF_toReal_eq_bornProb]
  rw [← htv]
  exact gr_angle_stability ϱ θ' n

/-- Corollary 4.2 (`cor:finite_precision_angles`), part 1: uniform approximation error
$|\widetilde{\theta}_{\mathbf{w}} - \theta_{\mathbf{w}}| \le \eta$ implies
$\mathrm{TV}(p, \widetilde{p}) \le \min(1, n\eta)$. -/
theorem finite_precision_angles_uniform (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (η : ℝ)
    (hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ η) :
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ min 1 ((n : ℝ) * η) :=
  gr_angle_stability_uniform ϱ θ' n η hη

/-- Corollary 4.2 (`cor:finite_precision_angles`), part 2: rounding to a grid of mesh $\Delta$
satisfying $|\widetilde{\theta}_{\mathbf{w}} - \theta_{\mathbf{w}}| \le \Delta / 2$ implies
$\mathrm{TV}(p, \widetilde{p}) \le \min(1, n\Delta / 2)$. -/
theorem finite_precision_angles_grid (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n : ℕ) (Δ : ℝ)
    (hΔ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Δ / 2) :
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ min 1 ((n : ℝ) * Δ / 2) := by
  simpa [mul_div_assoc] using finite_precision_angles_uniform ϱ θ' n (Δ / 2) hΔ

/-- Nearest-grid rounding operator $x \mapsto \Delta \cdot \mathrm{round}(x / \Delta)$ for a
uniform mesh spacing $\Delta$. -/
noncomputable def gridRound (Δ x : ℝ) : ℝ :=
  Δ * (round (x / Δ) : ℝ)

/-- Definitional expansion of `gridRound`. -/
theorem gridRound_def (Δ x : ℝ) :
    gridRound Δ x = Δ * (round (x / Δ) : ℝ) := rfl

/-- Uniform grid rounding error bound: for `0 < Δ`, `|gridRound Δ x - x| ≤ Δ / 2`. -/
theorem abs_gridRound_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |gridRound Δ x - x| ≤ Δ / 2 := by
  have hne : Δ ≠ 0 := ne_of_gt hΔ
  have hdiff : gridRound Δ x - x = Δ * ((round (x / Δ) : ℝ) - x / Δ) := by
    rw [gridRound_def]
    field_simp [hne]
  rw [hdiff, abs_mul, abs_of_pos hΔ, abs_sub_comm]
  calc
    Δ * |x / Δ - (round (x / Δ) : ℝ)| ≤ Δ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (abs_sub_round (x / Δ)) (le_of_lt hΔ)
    _ = Δ / 2 := by ring

/-- Concrete instantiation of Corollary 4.2 (`cor:finite_precision_angles`) using `gridRound Δ`
for any positive mesh spacing `0 < Δ`. -/
theorem finite_precision_angles_gridRound (ϱ : ℝ → ℝ) (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (grPMF ϱ n).tvDist (anglePMF (fun {_} w ↦ gridRound Δ (grAngle ϱ w)) n) ≤
      min 1 ((n : ℝ) * Δ / 2) :=
  finite_precision_angles_grid ϱ (fun {_} w ↦ gridRound Δ (grAngle ϱ w)) n Δ
    fun _ w ↦ abs_gridRound_sub_le hΔ (grAngle ϱ w)

/-- Remark 4.3 (`rem:physical_RY_angles`), general form: writing the implemented physical
$R_y$-angle as $\widetilde{\varphi}_{\mathbf{w}} = 2\theta_{\mathbf{w}} + \delta_{\mathbf{w}}$
so that $\widetilde{\theta}_{\mathbf{w}} = \widetilde{\varphi}_{\mathbf{w}} / 2$ yields
$\mathrm{TV}(p, \widetilde{p}) \le \min(1, \frac{1}{2} \sum_{m=0}^{n-1}
\max_{\mathbf{w} \in \mathbb{Z}_2^m} |\delta_{\mathbf{w}}|)$. -/
theorem physical_ry_angle_stability (ϱ : ℝ → ℝ)
    (φ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) :
    let θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun w ↦ φ' w / 2
    let δ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun w ↦ φ' w - 2 * grAngle ϱ w
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤
      min 1 ((1 / 2 : ℝ) * ∑ m ∈ Finset.range n,
        Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → Fin 2 ↦ |δ w|)) := by
  intro θ' δ
  refine (gr_angle_stability ϱ θ' n).trans (min_le_min le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  have herr : |θ' w - grAngle ϱ w| = (1 / 2 : ℝ) * |δ w| := by
    dsimp [θ', δ]
    rw [show φ' w / 2 - grAngle ϱ w = (1 / 2 : ℝ) * (φ' w - 2 * grAngle ϱ w) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [herr]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun u : Fin m → Fin 2 ↦ |δ u|) (Finset.mem_univ w)) (by norm_num)

/-- Remark 4.3 (`rem:physical_RY_angles`), uniform bound: if $|\delta_{\mathbf{w}}| \le \delta$
for all $0 \le m \le n - 1$, then $\mathrm{TV}(p, \widetilde{p}) \le \min(1, n\delta / 2)$. -/
theorem physical_ry_angle_stability_uniform (ϱ : ℝ → ℝ)
    (φ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (δ : ℝ)
    (hδ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |φ' w - 2 * grAngle ϱ w| ≤ δ) :
    let θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun w ↦ φ' w / 2
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ min 1 ((n : ℝ) * δ / 2) := by
  intro θ'
  have hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ δ / 2 := by
    intro m hm w
    dsimp [θ']
    rw [show φ' w / 2 - grAngle ϱ w = (φ' w - 2 * grAngle ϱ w) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hδ hm w) (by norm_num)
  simpa [mul_div_assoc] using gr_angle_stability_uniform ϱ θ' n (δ / 2) hη

/-- Joint non-vacuity witness instantiating the Section 4 stability bounds on the Section 5.1
piecewise-linear `tentDensity` with `n = 3` qubits and uniform grid spacing
`Δ = Real.pi / 2 ^ 8`. Demonstrates a genuine non-constant density, strictly non-zero rounding
perturbation at `![0]`, unitary perturbed state preparation, and a strictly non-trivial total
variation bound `(grPMF tentDensity 3).tvDist (anglePMF θ' 3) ≤ 3 * Δ / 2 < 1`. -/
theorem stability_tentDensity_witness :
    let Δ : ℝ := Real.pi / 2 ^ 8
    let θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun w ↦ gridRound Δ (grAngle tentDensity w)
    let U := grCircuitOf θ' 3
    let ρ := U * initialDensity 3 * Uᴴ
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tentDensity x) ∧
      (∫ x in (0 : ℝ)..1, tentDensity x = 1) ∧
      0 < Δ ∧
      (3 : ℝ) * Δ / 2 < 1 ∧
      U ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ ∧
      ρ.IsDensityMatrix ∧
      (∀ k : Fin 8, (grPMF tentDensity 3 k).toReal = dyadicProb tentDensity 3 k) ∧
      (∀ k : Fin 8,
        (anglePMF θ' 3 k).toReal =
          Matrix.bornProb ρ (compProjector (binaryEquiv 3 k))) ∧
      (∀ {m : ℕ}, m < 3 → ∀ w : Fin m → Fin 2, |θ' w - grAngle tentDensity w| ≤ Δ / 2) ∧
      θ' ![0] ≠ grAngle tentDensity ![0] ∧
      (grPMF tentDensity 3).tvDist (anglePMF θ' 3) ≤ (3 : ℝ) * Δ / 2 := by
  intro Δ θ' U ρ
  have hΔ_pos : 0 < Δ := by positivity
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hbound_lt : (3 : ℝ) * Δ / 2 < 1 := by
    dsimp [Δ]
    linarith
  have htv : (grPMF tentDensity 3).tvDist (anglePMF θ' 3) ≤ (3 : ℝ) * Δ / 2 := by
    have h := finite_precision_angles_gridRound tentDensity 3 hΔ_pos
    simpa [Δ, θ'] using h.trans (min_le_right 1 ((3 : ℝ) * Δ / 2))
  have hne_zero : θ' ![0] ≠ grAngle tentDensity ![0] := by
    dsimp [θ', gridRound]
    rw [tentDensity_angle_zero]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : Real.pi / 3 / Δ = (256 / 3 : ℝ) := by
      dsimp [Δ]
      field_simp [hpi_ne]
      norm_num
    have hround : round (Real.pi / 3 / Δ) = (85 : ℤ) := by
      rw [hdiv, round_eq_iff]
      norm_num
    rw [hround]
    intro heq
    have hval : (85 : ℝ) * (Real.pi / 2 ^ 8) = Real.pi / 3 := by
      simpa [Δ, mul_comm] using heq
    have hpi_cancel : ((85 : ℝ) / 2 ^ 8 - 1 / 3) * Real.pi = 0 := by
      linarith
    rcases mul_eq_zero.mp hpi_cancel with hcoeff | hpi0
    · norm_num at hcoeff
    · exact hpi_ne hpi0
  refine ⟨tentDensity_nonneg, tentDensity_integral_one, hΔ_pos, hbound_lt,
    grCircuitOf_mem_unitaryGroup θ' 3,
    isDensityMatrix_conj_initialDensity U (grCircuitOf_mem_unitaryGroup θ' 3),
    fun k ↦ grPMF_toReal_eq_dyadicProb tentDensity_nonneg tentDensity_integral_one 3 k,
    fun k ↦ anglePMF_toReal_eq_bornProb θ' 3 k,
    fun _ w ↦ abs_gridRound_sub_le hΔ_pos (grAngle tentDensity w),
    hne_zero, htv⟩

end StabilityTheorems

end Papers.arxiv_2601_17930
