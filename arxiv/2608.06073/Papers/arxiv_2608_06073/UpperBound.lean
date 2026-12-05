module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.WeightedTemplate
public import Papers.arxiv_2608_06073.Unavoidability

/-!
# Twelve-Vertex Template Certificate and Upper Bound on `clawThreshold` (`arXiv:2608.06073`)

The twelve-vertex weighted tournament template (`Table 1`, ), the finite
upper bound $u(n) \le 10\lfloor n / 21\rfloor + (n \bmod 21) - 1$ for $n \ge 441$, the $n = 21m$
specialization, and the asymptotic upper bound
$c_{\mathrm{claw}} = \limsup_{n \to \infty} u(n)/n \le 10/21$,
formalized from Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in
Tournaments* (`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- **Twelve-vertex template certificate**:
  - `Papers.arxiv_2608_06073.templateOut`, `Papers.arxiv_2608_06073.templateWeight`,
    `Papers.arxiv_2608_06073.templateY`, `Papers.arxiv_2608_06073.templateZ`,
    `Papers.arxiv_2608_06073.templateTournament`,
    `Papers.arxiv_2608_06073.isTournament_templateTournament`,
    `Papers.arxiv_2608_06073.templatePerm`,
    `Papers.arxiv_2608_06073.templateCertificate`,
    `Papers.arxiv_2608_06073.templateCertificate_totalWeight`,
    `Papers.arxiv_2608_06073.templateCertificate_surplus`.
- **Upper bound and `n = 21 * m` remark**:
  - `Papers.arxiv_2608_06073.exists_isTournament_not_containsCopy_twoThree`,
    `Papers.arxiv_2608_06073.exists_isTournament_not_containsCopy_twoThree_of_ge_441`,
    `Papers.arxiv_2608_06073.clawThreshold_le_of_ge_441`,
    `Papers.arxiv_2608_06073.card_parts_twoThreePartition_of_ge_441`,
    `Papers.arxiv_2608_06073.exists_isTournament_not_containsCopy_twoThree_mul_twentyOne`,
    `Papers.arxiv_2608_06073.card_parts_twoThreePartition_mul_twentyOne`,
    `Papers.arxiv_2608_06073.clawThreshold_twentyOne_mul_le`.
- **Asymptotic upper bound**:
  - `Papers.arxiv_2608_06073.limsup_clawThreshold_le_ten_div_twentyone`,
    `Papers.arxiv_2608_06073.clawConstant_le_ten_div_twentyone`.

## Source correspondence

- `final3__2_.tex`:
  - Section 4:
    - Table 1 (, lines 247–272) and
      (lines 274–291): `templateOut`, `templateWeight`, `templateY`, `templateZ`,
      `templateTournament`, `templatePerm`, `templateCertificate`,
      `templateCertificate_totalWeight`, `templateCertificate_surplus`.
    - Section 1 & Section 4 (, lines 58–61, 293–297):
      `exists_isTournament_not_containsCopy_twoThree`,
      `exists_isTournament_not_containsCopy_twoThree_of_ge_441`, `clawThreshold_le_of_ge_441`,
      `card_parts_twoThreePartition_of_ge_441`.
    - Remark (lines 299–301): `exists_isTournament_not_containsCopy_twoThree_mul_twentyOne`,
      `card_parts_twoThreePartition_mul_twentyOne`, `clawThreshold_twentyOne_mul_le`.
    - Section 1 (, lines 63–67):
      `limsup_clawThreshold_le_ten_div_twentyone`, `clawConstant_le_ten_div_twentyone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06073

open Finset

/-! ### 1. Twelve-Vertex Template Certificate -/

section TemplateCertificate

/-- Out-neighborhood sets `O_i` (`i ∈ Fin 12`, zero-indexed) for the twelve-vertex tournament
template. -/
def templateOut (i : Fin 12) : Finset (Fin 12) :=
  match i.1 with
  | 0 => {2, 4, 5, 6, 8, 9, 10}
  | 1 => {0, 2, 5, 7, 9, 10, 11}
  | 2 => {3, 4, 6, 8, 9}
  | 3 => {0, 1, 7, 10, 11}
  | 4 => {1, 3, 5, 8, 9, 10, 11}
  | 5 => {2, 3, 6, 8, 9}
  | 6 => {1, 3, 4, 8, 9}
  | 7 => {0, 2, 4, 5, 6}
  | 8 => {1, 3, 7, 10, 11}
  | 9 => {3, 7, 8, 10, 11}
  | 10 => {2, 5, 6, 7, 11}
  | 11 => {0, 2, 5, 6, 7}
  | _ => ∅

/-- Definitional unfolding of `templateOut`. -/
lemma templateOut_def (i : Fin 12) :
    templateOut i = match i.1 with
      | 0 => {2, 4, 5, 6, 8, 9, 10} | 1 => {0, 2, 5, 7, 9, 10, 11}
      | 2 => {3, 4, 6, 8, 9} | 3 => {0, 1, 7, 10, 11}
      | 4 => {1, 3, 5, 8, 9, 10, 11} | 5 => {2, 3, 6, 8, 9}
      | 6 => {1, 3, 4, 8, 9} | 7 => {0, 2, 4, 5, 6}
      | 8 => {1, 3, 7, 10, 11} | 9 => {3, 7, 8, 10, 11}
      | 10 => {2, 5, 6, 7, 11} | 11 => {0, 2, 5, 6, 7} | _ => ∅ := by
  rfl

/-- Positive weights `a_i` (`i ∈ Fin 12`, summing to `21`) for the template tournament. -/
def templateWeight (i : Fin 12) : ℕ :=
  match i.1 with | 3 => 4 | 6 => 4 | 7 => 4 | _ => 1

/-- Definitional unfolding of `templateWeight`. -/
lemma templateWeight_def (i : Fin 12) :
    templateWeight i = match i.1 with | 3 => 4 | 6 => 4 | 7 => 4 | _ => 1 := by
  rfl

/-- Witness subsets `Y_i ⊆ N⁻_H(i)` for the twelve-vertex template tournament. -/
def templateY (i : Fin 12) : Finset (Fin 12) :=
  match i.1 with
  | 0 => {7}
  | 1 => {3}
  | 2 => {0, 5, 7, 10, 11}
  | 3 => {2, 4, 5, 6, 8, 9}
  | 4 => {6}
  | 5 => {0, 7, 10, 11}
  | 6 => {0, 2, 5, 7, 10, 11}
  | 7 => {1, 3, 8, 9, 10, 11}
  | 8 => {2, 4, 5, 6, 9}
  | 9 => {2, 4, 5, 6}
  | 10 => {1, 3, 8, 9}
  | 11 => {1, 3, 8, 9, 10}
  | _ => ∅

/-- Definitional unfolding of `templateY`. -/
lemma templateY_def (i : Fin 12) :
    templateY i = match i.1 with
      | 0 => {7} | 1 => {3} | 2 => {0, 5, 7, 10, 11} | 3 => {2, 4, 5, 6, 8, 9}
      | 4 => {6} | 5 => {0, 7, 10, 11} | 6 => {0, 2, 5, 7, 10, 11}
      | 7 => {1, 3, 8, 9, 10, 11} | 8 => {2, 4, 5, 6, 9} | 9 => {2, 4, 5, 6}
      | 10 => {1, 3, 8, 9} | 11 => {1, 3, 8, 9, 10} | _ => ∅ := by
  rfl

/-- Witness subsets `Z_i ⊆ O_i` for the twelve-vertex template tournament. -/
def templateZ (i : Fin 12) : Finset (Fin 12) :=
  match i.1 with
  | 0 => {2, 4, 5, 6}
  | 1 => {0, 7, 10, 11}
  | 2 => {6}
  | 3 => ∅
  | 4 => {1, 3, 8, 9}
  | 5 => {2, 6}
  | 6 => ∅
  | 7 => ∅
  | 8 => {3}
  | 9 => {3, 8}
  | 10 => {7, 11}
  | 11 => {7}
  | _ => ∅

/-- Definitional unfolding of `templateZ`. -/
lemma templateZ_def (i : Fin 12) :
    templateZ i = match i.1 with
      | 0 => {2, 4, 5, 6} | 1 => {0, 7, 10, 11} | 2 => {6} | 3 => ∅
      | 4 => {1, 3, 8, 9} | 5 => {2, 6} | 6 => ∅ | 7 => ∅ | 8 => {3}
      | 9 => {3, 8} | 10 => {7, 11} | 11 => {7} | _ => ∅ := by
  rfl

/-- The twelve-vertex template tournament on `Fin 12` defined by `templateOut`. -/
def templateTournament : Digraph (Fin 12) where
  Adj i j := j ∈ templateOut i

/-- Definitional unfolding of `templateTournament`. -/
lemma templateTournament_def : templateTournament = ⟨fun i j ↦ j ∈ templateOut i⟩ := by
  rfl

/-- Adjacency characterization for `templateTournament`. -/
@[simp, grind =]
theorem templateTournament_adj (i j : Fin 12) :
    templateTournament.Adj i j ↔ j ∈ templateOut i := by
  rfl

/-- Decidable adjacency instance for `templateTournament`. -/
instance instDecidableRelTemplateTournamentAdj : DecidableRel templateTournament.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j ∈ templateOut i))

/-- The order-three permutation `(0 1 4)(3 6 7)(2 11 8)(5 10 9)` on `Fin 12` acting as an
automorphism of the twelve-vertex template data. -/
def templatePerm : Equiv.Perm (Fin 12) :=
  let step : Fin 12 → Fin 12 := fun i ↦ match i.1 with
    | 0 => 1 | 1 => 4 | 2 => 11 | 3 => 6 | 4 => 0 | 5 => 10
    | 6 => 7 | 7 => 3 | 8 => 2 | 9 => 5 | 10 => 9 | _ => 8
  { toFun := step
    invFun := fun i ↦ step (step i)
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl }

private def templateOutList (i : Fin 12) : List (Fin 12) :=
  match i.1 with
  | 0 => [2, 4, 5, 6, 8, 9, 10] | 1 => [0, 2, 5, 7, 9, 10, 11]
  | 2 => [3, 4, 6, 8, 9] | 3 => [0, 1, 7, 10, 11]
  | 4 => [1, 3, 5, 8, 9, 10, 11] | 5 => [2, 3, 6, 8, 9]
  | 6 => [1, 3, 4, 8, 9] | 7 => [0, 2, 4, 5, 6]
  | 8 => [1, 3, 7, 10, 11] | 9 => [3, 7, 8, 10, 11]
  | 10 => [2, 5, 6, 7, 11] | 11 => [0, 2, 5, 6, 7] | _ => []

private def templateYList (i : Fin 12) : List (Fin 12) :=
  match i.1 with
  | 0 => [7] | 1 => [3] | 2 => [0, 5, 7, 10, 11] | 3 => [2, 4, 5, 6, 8, 9]
  | 4 => [6] | 5 => [0, 7, 10, 11] | 6 => [0, 2, 5, 7, 10, 11]
  | 7 => [1, 3, 8, 9, 10, 11] | 8 => [2, 4, 5, 6, 9] | 9 => [2, 4, 5, 6]
  | 10 => [1, 3, 8, 9] | 11 => [1, 3, 8, 9, 10] | _ => []

private def templateZList (i : Fin 12) : List (Fin 12) :=
  match i.1 with
  | 0 => [2, 4, 5, 6] | 1 => [0, 7, 10, 11] | 2 => [6] | 3 => []
  | 4 => [1, 3, 8, 9] | 5 => [2, 6] | 6 => [] | 7 => [] | 8 => [3]
  | 9 => [3, 8] | 10 => [7, 11] | 11 => [7] | _ => []

private lemma mem_templateOut_iff (i j : Fin 12) :
    j ∈ templateOut i ↔ j ∈ templateOutList i := by
  fin_cases i <;> simp [templateOut_def, templateOutList]

private lemma mem_templateY_iff (i j : Fin 12) :
    j ∈ templateY i ↔ j ∈ templateYList i := by
  fin_cases i <;> simp [templateY_def, templateYList]

private lemma mem_templateZ_iff (i j : Fin 12) :
    j ∈ templateZ i ↔ j ∈ templateZList i := by
  fin_cases i <;> simp [templateZ_def, templateZList]

private lemma templateWeight_perm (i : Fin 12) :
    templateWeight (templatePerm i) = templateWeight i := by
  fin_cases i <;> rfl

private lemma templateOut_perm (i j : Fin 12) :
    templatePerm j ∈ templateOut (templatePerm i) ↔ j ∈ templateOut i := by
  rw [mem_templateOut_iff, mem_templateOut_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma templateY_perm (i j : Fin 12) :
    templatePerm j ∈ templateY (templatePerm i) ↔ j ∈ templateY i := by
  rw [mem_templateY_iff, mem_templateY_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma templateZ_perm (i j : Fin 12) :
    templatePerm j ∈ templateZ (templatePerm i) ↔ j ∈ templateZ i := by
  rw [mem_templateZ_iff, mem_templateZ_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma templatePerm_orbit_mem (i : Fin 12) :
    ∃ r ∈ ([0, 2, 3, 5] : List (Fin 12)),
      i = r ∨ i = templatePerm r ∨ i = templatePerm (templatePerm r) := by
  fin_cases i <;> decide

private lemma forall_of_templatePerm_orbit {P : Fin 12 → Prop}
    (hstep : ∀ i : Fin 12, P i → P (templatePerm i))
    (hrep : ∀ r ∈ ([0, 2, 3, 5] : List (Fin 12)), P r) (i : Fin 12) : P i := by
  obtain ⟨r, hr, hcase⟩ := templatePerm_orbit_mem i
  rcases hcase with rfl | rfl | rfl
  · exact hrep i hr
  · exact hstep r (hrep r hr)
  · exact hstep (templatePerm r) (hstep r (hrep r hr))

private lemma templateOut_dich_rep :
    ∀ r ∈ ([0, 2, 3, 5] : List (Fin 12)), ∀ j : Fin 12,
      r ≠ j → (j ∈ templateOut r ↔ r ∉ templateOut j) := by
  intro r hr j hne
  rw [mem_templateOut_iff, mem_templateOut_iff]
  revert hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide

/-- `templateTournament` is a tournament on `Fin 12`. -/
theorem isTournament_templateTournament : templateTournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [templateTournament_adj, mem_templateOut_iff]
    fin_cases i <;> decide
  · refine forall_of_templatePerm_orbit (P := fun i ↦ ∀ j : Fin 12,
        i ≠ j → (templateTournament.Adj i j ↔ ¬ templateTournament.Adj j i)) ?_ ?_
    · intro i hi j hne
      obtain ⟨j', rfl⟩ := templatePerm.surjective j
      have hne' : i ≠ j' := fun heq ↦ hne (congrArg templatePerm heq)
      simpa [templateTournament_adj, templateOut_perm] using hi j' hne'
    · intro r hr j hne
      simpa [templateTournament_adj] using templateOut_dich_rep r hr j hne

private lemma templateY_subset_in_rep :
    ∀ r ∈ ([0, 2, 3, 5] : List (Fin 12)), ∀ j ∈ templateY r, templateTournament.Adj j r := by
  intro r hr j hj
  rw [mem_templateY_iff] at hj
  rw [templateTournament_adj, mem_templateOut_iff]
  revert hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide

private lemma templateZ_subset_out_rep :
    ∀ r ∈ ([0, 2, 3, 5] : List (Fin 12)), ∀ j ∈ templateZ r, templateTournament.Adj r j := by
  intro r hr j hj
  rw [mem_templateZ_iff] at hj
  rw [templateTournament_adj, mem_templateOut_iff]
  revert hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide

private lemma templateY_to_Z_rep :
    ∀ r ∈ ([0, 2, 3, 5] : List (Fin 12)),
      ∀ y ∈ templateY r, ∀ z ∈ templateZ r, templateTournament.Adj y z := by
  intro r hr y hy z hz
  rw [mem_templateY_iff] at hy
  rw [mem_templateZ_iff] at hz
  rw [templateTournament_adj, mem_templateOut_iff]
  revert hy hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · change y ∈ ([7] : List (Fin 12)) → z ∈ ([2, 4, 5, 6] : List (Fin 12)) →
      z ∈ templateOutList y
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro rfl (rfl | rfl | rfl | rfl) <;> decide
  · change y ∈ ([0, 5, 7, 10, 11] : List (Fin 12)) → z ∈ ([6] : List (Fin 12)) →
      z ∈ templateOutList y
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl) rfl <;> decide
  · change _ → z ∈ ([] : List (Fin 12)) → _
    simp
  · change y ∈ ([0, 7, 10, 11] : List (Fin 12)) → z ∈ ([2, 6] : List (Fin 12)) →
      z ∈ templateOutList y
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl) (rfl | rfl) <;> decide

private lemma rootOutFinset_templateTournament (i : Fin 12) :
    rootOutFinset templateTournament i = templateOut i := by
  ext j
  simp [mem_rootOutFinset, templateTournament_adj]

private lemma sum_templateWeight_map_perm (S : Finset (Fin 12)) :
    ∑ j ∈ S.map templatePerm.toEmbedding, templateWeight j = ∑ j ∈ S, templateWeight j := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ templateWeight_perm j

private lemma templateOut_map_perm (i : Fin 12) :
    templateOut (templatePerm i) = (templateOut i).map templatePerm.toEmbedding := by
  ext j; obtain ⟨j', rfl⟩ := templatePerm.surjective j; simp [templateOut_perm]

private lemma templateY_map_perm (i : Fin 12) :
    templateY (templatePerm i) = (templateY i).map templatePerm.toEmbedding := by
  ext j; obtain ⟨j', rfl⟩ := templatePerm.surjective j; simp [templateY_perm]

private lemma templateZ_map_perm (i : Fin 12) :
    templateZ (templatePerm i) = (templateZ i).map templatePerm.toEmbedding := by
  ext j; obtain ⟨j', rfl⟩ := templatePerm.surjective j; simp [templateZ_perm]

private lemma sum_templateWeight_of_list {S : Finset (Fin 12)} {L : List (Fin 12)}
    (hmem : ∀ j, j ∈ S ↔ j ∈ L) (hnodup : L.Nodup) :
    ∑ j ∈ S, templateWeight j = (L.map templateWeight).sum := by
  have h : S = L.toFinset := by ext j; simp [hmem]
  rw [h, List.sum_toFinset _ hnodup]

private lemma template_balance_eq (i : Fin 12) :
    (∑ j ∈ templateY i, templateWeight j) + (∑ j ∈ templateZ i, templateWeight j) =
      (∑ j ∈ templateOut i, templateWeight j) + 1 := by
  refine forall_of_templatePerm_orbit (P := fun k ↦
      (∑ j ∈ templateY k, templateWeight j) + (∑ j ∈ templateZ k, templateWeight j) =
        (∑ j ∈ templateOut k, templateWeight j) + 1) ?_ ?_ i
  · intro k hk
    rw [templateY_map_perm, templateZ_map_perm, templateOut_map_perm,
      sum_templateWeight_map_perm, sum_templateWeight_map_perm, sum_templateWeight_map_perm]
    exact hk
  · intro r hr
    have hY : ∑ j ∈ templateY r, templateWeight j =
        ((templateYList r).map templateWeight).sum :=
      sum_templateWeight_of_list (mem_templateY_iff r) (by fin_cases r <;> decide)
    have hZ : ∑ j ∈ templateZ r, templateWeight j =
        ((templateZList r).map templateWeight).sum :=
      sum_templateWeight_of_list (mem_templateZ_iff r) (by fin_cases r <;> decide)
    have hO : ∑ j ∈ templateOut r, templateWeight j =
        ((templateOutList r).map templateWeight).sum :=
      sum_templateWeight_of_list (mem_templateOut_iff r) (by fin_cases r <;> decide)
    rw [hY, hZ, hO]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- The twelve-vertex weighted Hall certificate constructed from `templateOut`, `templateWeight`,
`templateY`, and `templateZ`. -/
def templateCertificate : WeightedHallCertificate where
  q := 12
  q_pos := by decide
  H := templateTournament
  isTournament_H := isTournament_templateTournament
  weight := templateWeight
  weight_pos := fun i ↦ by fin_cases i <;> decide
  Y := templateY
  Z := templateZ
  Y_subset_in := by
    refine forall_of_templatePerm_orbit (P := fun i ↦
        ∀ j ∈ templateY i, templateTournament.Adj j i) ?_ templateY_subset_in_rep
    intro i hi j hj
    obtain ⟨j', rfl⟩ := templatePerm.surjective j
    rw [templateY_perm] at hj
    simpa [templateTournament_adj, templateOut_perm] using hi j' hj
  Z_subset_out := by
    refine forall_of_templatePerm_orbit (P := fun i ↦
        ∀ j ∈ templateZ i, templateTournament.Adj i j) ?_ templateZ_subset_out_rep
    intro i hi j hj
    obtain ⟨j', rfl⟩ := templatePerm.surjective j
    rw [templateZ_perm] at hj
    simpa [templateTournament_adj, templateOut_perm] using hi j' hj
  Y_to_Z := by
    refine forall_of_templatePerm_orbit (P := fun i ↦
        ∀ y ∈ templateY i, ∀ z ∈ templateZ i, templateTournament.Adj y z) ?_ templateY_to_Z_rep
    intro i hi y hy z hz
    obtain ⟨y', rfl⟩ := templatePerm.surjective y
    obtain ⟨z', rfl⟩ := templatePerm.surjective z
    rw [templateY_perm] at hy
    rw [templateZ_perm] at hz
    simpa [templateTournament_adj, templateOut_perm] using hi y' hy z' hz
  surplus_pos := fun i ↦ by
    rw [rootOutFinset_templateTournament, template_balance_eq i]
    omega

/-- The total weight of `templateCertificate` is `21`. -/
theorem templateCertificate_totalWeight : templateCertificate.totalWeight = 21 := by
  rw [WeightedHallCertificate.totalWeight_def]
  change ∑ i : Fin 12, templateWeight i = 21
  have huniv : (Finset.univ : Finset (Fin 12)) = (List.finRange 12).toFinset := by
    ext i
    simp
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange 12)]
  decide

/-- The Hall surplus of `templateCertificate` is `1`. -/
theorem templateCertificate_surplus : templateCertificate.surplus = 1 := by
  rw [WeightedHallCertificate.surplus_def]
  have hconst : ∀ i : Fin 12,
      (∑ j ∈ templateCertificate.Y i, templateCertificate.weight j) +
        (∑ j ∈ templateCertificate.Z i, templateCertificate.weight j) -
        ∑ j ∈ rootOutFinset templateCertificate.H i, templateCertificate.weight j = 1 := by
    intro i
    change (∑ j ∈ templateY i, templateWeight j) + (∑ j ∈ templateZ i, templateWeight j) -
        ∑ j ∈ rootOutFinset templateTournament i, templateWeight j = 1
    rw [rootOutFinset_templateTournament, template_balance_eq i]
    omega
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 12))).trans_eq (hconst 0)
  · rw [Finset.le_inf'_iff]
    intro i _
    exact (hconst i).ge

end TemplateCertificate

/-! ### 2. Avoidable Claws, Upper Bound on `clawThreshold`, and `n = 21 * m` Specialization -/

section UpperBound

/-- For all `m` and `ℓ` with `ℓ + 1 ≤ m`, there exists a tournament on `21 * m + ℓ` vertices
containing no copy of `clawDigraph (twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1))`. -/
theorem exists_isTournament_not_containsCopy_twoThree {m ℓ : ℕ} (hm : ℓ + 1 ≤ m) :
    ∃ T : Digraph (Fin (21 * m + ℓ)), T.IsTournament ∧
      ¬ (clawDigraph (twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1))).ContainsCopy T := by
  let e : Fin templateCertificate.q → ℕ :=
    fun i ↦ if i = ⟨0, templateCertificate.q_pos⟩ then ℓ else 0
  have he_sum : ∑ i : Fin templateCertificate.q, e i = ℓ := by simp [e]
  let sizes : Fin templateCertificate.q → ℕ := fun i ↦ templateCertificate.weight i * m + e i
  have hsizes_sum : ∑ i : Fin templateCertificate.q, sizes i = 21 * m + ℓ := by
    calc
      ∑ i : Fin templateCertificate.q, sizes i
          = (∑ i : Fin templateCertificate.q, templateCertificate.weight i) * m +
              ∑ i : Fin templateCertificate.q, e i := by
            simp only [sizes, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = templateCertificate.totalWeight * m + ℓ := by
            rw [WeightedHallCertificate.totalWeight_def, he_sum]
      _ = 21 * m + ℓ := by rw [templateCertificate_totalWeight]
  obtain ⟨Tfib, -, hTblow, hcard_eq⟩ :=
    exists_blowup_tournament_of_card templateCertificate.isTournament_H sizes
  let Tblow : Digraph (Σ i : Fin templateCertificate.q, Fin (sizes i)) :=
    blowup templateCertificate.H Tfib
  have hcard_fin :
      Fintype.card (Σ i : Fin templateCertificate.q, Fin (sizes i)) = 21 * m + ℓ :=
    hcard_eq.trans hsizes_sum
  let equiv : (Σ i : Fin templateCertificate.q, Fin (sizes i)) ≃ Fin (21 * m + ℓ) :=
    Fintype.equivFinOfCardEq hcard_fin
  let T : Digraph (Fin (21 * m + ℓ)) := ⟨fun a b ↦ Tblow.Adj (equiv.symm a) (equiv.symm b)⟩
  let φ : Tblow.Iso T :=
    { toEquiv := equiv
      map_rel_iff' := by intro a b; simp [T] }
  refine ⟨T, φ.isTournament_iff.mp hTblow, fun hcopy ↦ ?_⟩
  obtain ⟨f⟩ := φ.containsCopy_iff_right.mpr hcopy
  have hlow := templateCertificate.le_rootDeficiency_blowup Tfib m e
    (fun i ↦ Fintype.card_fin (sizes i)) (f none)
  rw [templateCertificate_surplus, he_sum] at hlow
  have hpart_card :
      Fintype.card (Σ i : Fin templateCertificate.q, Fin (sizes i)) =
        (3 * (m - ℓ - 1) + 2 * (9 * m + 2 * ℓ + 1)) + 1 := by
    rw [hcard_fin]
    omega
  have hup := rootDeficiency_le_excess_of_copy hTblow hpart_card f
  rw [partitionExcess_twoThreePartition] at hup
  omega

/-- For every `n ≥ 441`, writing `m = n / 21` and `ℓ = n % 21`, there exists an `n`-vertex
tournament avoiding `clawDigraph (twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1))`. -/
theorem exists_isTournament_not_containsCopy_twoThree_of_ge_441 {n : ℕ} (hn : 441 ≤ n) :
    let m := n / 21
    let ℓ := n % 21
    ∃ T : Digraph (Fin n), T.IsTournament ∧
      ¬ (clawDigraph (twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1))).ContainsCopy T := by
  have hm : n % 21 + 1 ≤ n / 21 := by omega
  obtain ⟨T₀, hT₀, hfree₀⟩ := exists_isTournament_not_containsCopy_twoThree hm
  have hdiv : 21 * (n / 21) + n % 21 = n := Nat.div_add_mod n 21
  let e : Fin (21 * (n / 21) + n % 21) ≃ Fin n := (Fin.castOrderIso hdiv).toEquiv
  let T : Digraph (Fin n) := ⟨fun a b ↦ T₀.Adj (e.symm a) (e.symm b)⟩
  let φ : T₀.Iso T :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T] }
  exact ⟨T, φ.isTournament_iff.mp hT₀, fun hcopy ↦
    hfree₀ (φ.containsCopy_iff_right.mpr hcopy)⟩

private theorem clawThreshold_twentyOne_mul_add_le {m ℓ : ℕ} (hm : ℓ + 1 ≤ m) :
    clawThreshold (21 * m + ℓ) ≤ 10 * m + ℓ - 1 := by
  let r := m - ℓ - 1
  let s := 9 * m + 2 * ℓ + 1
  have hsum : 3 * r + 2 * s = 21 * m + ℓ - 1 := by omega
  let μ : Nat.Partition (21 * m + ℓ - 1) :=
    Equiv.cast (congrArg Nat.Partition hsum) (twoThreePartition r s)
  have hparts : μ.parts = (twoThreePartition r s).parts :=
    TauCeti.parts_equivCast hsum (twoThreePartition r s)
  have hcard_parts : μ.parts.card = 10 * m + ℓ := by
    rw [hparts, card_parts_twoThreePartition]
    omega
  have hnot_unav : ¬ IsUnavoidable (clawDigraph μ) := by
    intro hunav
    obtain ⟨T, hT, hnot⟩ := exists_isTournament_not_containsCopy_twoThree hm
    have hcardV : Fintype.card (Fin (21 * m + ℓ)) =
        Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) := by
      rw [Fintype.card_fin, card_clawVertex_partition]
      omega
    obtain ⟨f⟩ := hunav.containsCopy hcardV hT
    have hcopy : (clawDigraph (twoThreePartition r s)).ContainsCopy T := by
      have hmem : (clawDigraph μ).ContainsCopy T := ⟨f⟩
      rwa [clawDigraph_def, hparts, ← clawDigraph_def] at hmem
    exact hnot hcopy
  by_contra hlt
  have hle : 10 * m + ℓ ≤ clawThreshold (21 * m + ℓ) := by omega
  exact hnot_unav ((le_clawThreshold_iff (by omega)).mp hle μ hcard_parts.le)

/-- Upper bound on the claw threshold: for every `n ≥ 441`, `u(n) ≤ 10 * (n / 21) + n % 21 - 1`.
-/
theorem clawThreshold_le_of_ge_441 {n : ℕ} (hn : 441 ≤ n) :
    clawThreshold n ≤ 10 * (n / 21) + n % 21 - 1 := by
  have hm : n % 21 + 1 ≤ n / 21 := by omega
  have h := clawThreshold_twentyOne_mul_add_le hm
  rwa [Nat.div_add_mod n 21] at h

/-- For `n ≥ 441`, writing `m = n / 21` and `ℓ = n % 21`, the avoided claw
`twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1)` has degree `10 * m + ℓ`. -/
theorem card_parts_twoThreePartition_of_ge_441 {n : ℕ} (hn : 441 ≤ n) :
    let m := n / 21
    let ℓ := n % 21
    (twoThreePartition (m - ℓ - 1) (9 * m + 2 * ℓ + 1)).parts.card = 10 * m + ℓ := by
  dsimp only
  rw [card_parts_twoThreePartition]
  omega

/-- For every `m ≥ 1`, there exists a tournament on `21 * m` vertices containing no copy of
`clawDigraph (twoThreePartition (m - 1) (9 * m + 1))`. -/
theorem exists_isTournament_not_containsCopy_twoThree_mul_twentyOne {m : ℕ} (hm : 1 ≤ m) :
    ∃ T : Digraph (Fin (21 * m)), T.IsTournament ∧
      ¬ (clawDigraph (twoThreePartition (m - 1) (9 * m + 1))).ContainsCopy T :=
  exists_isTournament_not_containsCopy_twoThree (m := m) (ℓ := 0) (by omega)

/-- For `1 ≤ m`, the claw `clawDigraph (twoThreePartition (m - 1) (9 * m + 1))` avoided in
`21 * m`-vertex tournaments has degree `10 * m`. -/
theorem card_parts_twoThreePartition_mul_twentyOne {m : ℕ} (hm : 1 ≤ m) :
    (twoThreePartition (m - 1) (9 * m + 1)).parts.card = 10 * m := by
  rw [card_parts_twoThreePartition]
  omega

/-- Specialization at `n = 21 * m` (`1 ≤ m`): `clawThreshold (21 * m) ≤ 10 * m - 1`, matching the
avoided degree-`10 * m` claw `clawDigraph (twoThreePartition (m - 1) (9 * m + 1))`. -/
theorem clawThreshold_twentyOne_mul_le {m : ℕ} (hm : 1 ≤ m) :
    clawThreshold (21 * m) ≤ 10 * m - 1 :=
  clawThreshold_twentyOne_mul_add_le (m := m) (ℓ := 0) (by omega)

end UpperBound

/-! ### 3. Asymptotic Upper Bound -/

section AsymptoticUpperBound

/-- The normalized claw threshold satisfies `limsup_{n → ∞} u(n) / n ≤ 10 / 21`. -/
theorem limsup_clawThreshold_le_ten_div_twentyone :
    Filter.limsup (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop ≤ 10 / 21 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (20 / ε)
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop clawThreshold_div_nonneg) ?_
  refine Filter.eventually_atTop.mpr ⟨max 441 N₀, fun n hn ↦ ?_⟩
  have hn441 : 441 ≤ n := (le_max_left 441 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 441 N₀).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnat : 21 * clawThreshold n ≤ 10 * n + 420 := by
    have hbound := clawThreshold_le_of_ge_441 hn441
    have hdiv : 21 * (n / 21) + n % 21 = n := Nat.div_add_mod n 21
    have hmod : n % 21 ≤ 20 := by omega
    omega
  have hreal : (clawThreshold n : ℝ) / (n : ℝ) ≤ 10 / 21 + 20 / (n : ℝ) := by
    have hle : 21 * (clawThreshold n : ℝ) ≤ 10 * (n : ℝ) + 420 := by exact_mod_cast hnat
    rw [div_le_iff₀ hn_pos]
    have hmul : (10 / 21 + 20 / (n : ℝ)) * (n : ℝ) = (10 * (n : ℝ) + 420) / 21 := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    rw [hmul]
    exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have hN₀_lt : 20 / ε < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN₀)
  have hdiv_lt : 20 / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hN₀_lt)
  linarith

/-- The asymptotic claw constant satisfies `c_claw ≤ 10 / 21`. -/
theorem clawConstant_le_ten_div_twentyone : clawConstant ≤ 10 / 21 := by
  rw [clawConstant_def]
  exact limsup_clawThreshold_le_ten_div_twentyone

end AsymptoticUpperBound

end Papers.arxiv_2608_06073
