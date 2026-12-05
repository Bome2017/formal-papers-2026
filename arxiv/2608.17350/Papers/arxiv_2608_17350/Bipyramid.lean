module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The Pentagonal-Bipyramid Obstruction and Odd Bipyramids

Formalizes the pentagonal bipyramid $B = C_5 * \overline{K_2}$
(`abPentagonalBipyramid`), its explicit spherical triangulation rotation system
(`abPentagonalBipyramidRotation`), the two-edge decorated rim matching
$Q = \{01, 23\}$ (`abBipyramidDecorated`) and its induced-forest penalty functional
$\phi(S)$ (`abBipyramidPhi`), the bipyramid obstruction bound $\phi(S) \le 3$ with
equality witness $S = \{0, 2, 5\}$, and the general odd bipyramid family
$B_r = C_{2r+1} * \overline{K_2}$ (`abOddBipyramid`) with maximum rim matching
(`abOddBipyramidMatching`) and induced-forest ratio minimization at $r = 2$.

## Main declarations

* **Pentagonal bipyramid and spherical triangulation**:
  `Papers.arxiv_2608_17350.abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.card_edgeFinset_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.connected_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.abPentagonalBipyramidNext`,
  `Papers.arxiv_2608_17350.abPentagonalBipyramidRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abPentagonalBipyramidRotation`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abPentagonalBipyramidRotation`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.isMaximalPlanarGraph_abPentagonalBipyramid`.
* **Decorated matching $Q = \{01, 23\}$ and bipyramid obstruction**:
  `Papers.arxiv_2608_17350.abBipyramidDecorated`,
  `Papers.arxiv_2608_17350.abBipyramidDecorated_subset_edgeSet`,
  `Papers.arxiv_2608_17350.ncard_abBipyramidDecorated`,
  `Papers.arxiv_2608_17350.abBipyramidPhi`,
  `Papers.arxiv_2608_17350.ncard_abBipyramidDecorated_induced_le_card`,
  `Papers.arxiv_2608_17350.abBipyramidPhi_eq_card_sub_ncard`,
  `Papers.arxiv_2608_17350.coe_abBipyramidPhi`,
  `Papers.arxiv_2608_17350.abBipyramidPhi_le_three_of_isAcyclic`,
  `Papers.arxiv_2608_17350.abBipyramidWitness`,
  `Papers.arxiv_2608_17350.isAcyclic_induce_abBipyramidWitness`,
  `Papers.arxiv_2608_17350.abBipyramidPhi_abBipyramidWitness`.
* **General odd bipyramids $B_r = C_{2r+1} * \overline{K_2}$ ($r \ge 2$)**:
  `Papers.arxiv_2608_17350.abOddBipyramid`, `Papers.arxiv_2608_17350.abOddBipyramidTwoIso`,
  `Papers.arxiv_2608_17350.abOddBipyramidMatching`,
  `Papers.arxiv_2608_17350.abOddBipyramidMatching_subset_edgeSet`,
  `Papers.arxiv_2608_17350.ncard_abOddBipyramidMatching`,
  `Papers.arxiv_2608_17350.ncard_abOddBipyramidMatching_induced_le_card`,
  `Papers.arxiv_2608_17350.card_sub_ncard_abOddBipyramidMatching_le_of_isAcyclic`,
  `Papers.arxiv_2608_17350.abOddBipyramidWitness`,
  `Papers.arxiv_2608_17350.isAcyclic_induce_abOddBipyramidWitness`,
  `Papers.arxiv_2608_17350.card_sub_ncard_abOddBipyramidMatching_abOddBipyramidWitness`,
  `Papers.arxiv_2608_17350.abOddBipyramid_ratio_eq_half_sub`,
  `Papers.arxiv_2608_17350.fifteen_div_thirtyOne_le_abOddBipyramid_ratio`,
  `Papers.arxiv_2608_17350.abOddBipyramid_ratio_eq_fifteen_div_thirtyOne_iff`.

## Source correspondence

Corresponds to `disproving_albertson_berman_15_31.tex`, Section 4
("The pentagonal-bipyramid obstruction", lines 507–624):
* Base graph $B = C_5 * \overline{K_2}$ and spherical triangulation —
  `abPentagonalBipyramid`, `abPentagonalBipyramidRotation`,
  `isTriangularRotation_abPentagonalBipyramidRotation`,
  `isTopologicallyPlanar_abPentagonalBipyramid`,
  `isMaximalPlanarGraph_abPentagonalBipyramid`.
* `\label{lem:bipyramid}` (Lemma 4.1) — `abBipyramidPhi_le_three_of_isAcyclic`,
  `isAcyclic_induce_abBipyramidWitness`,
  `abBipyramidPhi_abBipyramidWitness`.
* `\label{rem:odd}` (Remark 4.2) — `abOddBipyramid`,
  `abOddBipyramidMatching`,
  `card_sub_ncard_abOddBipyramidMatching_le_of_isAcyclic`,
  `isAcyclic_induce_abOddBipyramidWitness`,
  `card_sub_ncard_abOddBipyramidMatching_abOddBipyramidWitness`,
  `abOddBipyramid_ratio_eq_half_sub`,
  `fifteen_div_thirtyOne_le_abOddBipyramid_ratio`,
  `abOddBipyramid_ratio_eq_fifteen_div_thirtyOne_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17350

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Pentagonal Bipyramid $B = C_5 * \overline{K_2}$ and Spherical Rotation -/

/-- The pentagonal bipyramid $B = C_5 * \overline{K_2}$ on `Fin 7`, with rim cycle `0-1-2-3-4-0`
and two nonadjacent apices `5, 6` each joined to all five rim vertices `0, 1, 2, 3, 4`. -/
@[expose]
def abPentagonalBipyramid : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (u.val < 5 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val < 5)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hcyc⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, hcyc.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Decidability of adjacency in `abPentagonalBipyramid`. -/
instance instDecidableRelAbPentagonalBipyramidAdj : DecidableRel abPentagonalBipyramid.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (u.val < 5 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val < 5)

/-- Definitional characterization of `abPentagonalBipyramid`. -/
theorem abPentagonalBipyramid_def (u v : Fin 7) :
    abPentagonalBipyramid.Adj u v =
      ((u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
        (u.val < 5 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val < 5)) := rfl

/-- Adjacency characterization for `abPentagonalBipyramid`. -/
@[simp, grind =]
theorem abPentagonalBipyramid_adj (u v : Fin 7) :
    abPentagonalBipyramid.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
        (u.val < 5 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val < 5) := Iff.rfl

/-- The pentagonal bipyramid `abPentagonalBipyramid` has exactly `15` edges (`edgeFinset.card`). -/
theorem card_edgeFinset_abPentagonalBipyramid :
    abPentagonalBipyramid.edgeFinset.card = 15 := by
  decide

/-- The pentagonal bipyramid `abPentagonalBipyramid` has `edgeSet.ncard = 15`. -/
theorem ncard_edgeSet_abPentagonalBipyramid :
    abPentagonalBipyramid.edgeSet.ncard = 15 := by
  rw [← abPentagonalBipyramid.coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_abPentagonalBipyramid]

/-- The pentagonal bipyramid `abPentagonalBipyramid` is connected. -/
theorem connected_abPentagonalBipyramid : abPentagonalBipyramid.Connected := by
  have hr5 : ∀ v : Fin 7, abPentagonalBipyramid.Reachable 5 v := fun v ↦ by
    fin_cases v <;> first
      | exact Adj.reachable (by decide)
      | exact Reachable.refl 5
      | exact (Adj.reachable (v := (0 : Fin 7)) (by decide)).trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr5 u).symm.trans (hr5 v)⟩

/-- Cyclic neighbor successor table for the spherical embedding of `abPentagonalBipyramid`:
`0:[4,5,1,6]`, `1:[0,5,2,6]`, `2:[1,5,3,6]`, `3:[2,5,4,6]`, `4:[3,5,0,6]`,
`5:[0,4,3,2,1]`, `6:[0,1,2,3,4]`, fixing non-neighbors. -/
@[expose]
def abPentagonalBipyramidNext (u v : Fin 7) : Fin 7 :=
  match u with
  | 0 => match v with | 4 => 5 | 5 => 1 | 1 => 6 | 6 => 4 | x => x
  | 1 => match v with | 0 => 5 | 5 => 2 | 2 => 6 | 6 => 0 | x => x
  | 2 => match v with | 1 => 5 | 5 => 3 | 3 => 6 | 6 => 1 | x => x
  | 3 => match v with | 2 => 5 | 5 => 4 | 4 => 6 | 6 => 2 | x => x
  | 4 => match v with | 3 => 5 | 5 => 0 | 0 => 6 | 6 => 3 | x => x
  | 5 => match v with | 0 => 4 | 4 => 3 | 3 => 2 | 2 => 1 | 1 => 0 | x => x
  | 6 => match v with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | x => x

/-- Definitional characterization of `abPentagonalBipyramidNext`. -/
theorem abPentagonalBipyramidNext_def (u v : Fin 7) :
    abPentagonalBipyramidNext u v =
      match u with
      | 0 => match v with | 4 => 5 | 5 => 1 | 1 => 6 | 6 => 4 | x => x
      | 1 => match v with | 0 => 5 | 5 => 2 | 2 => 6 | 6 => 0 | x => x
      | 2 => match v with | 1 => 5 | 5 => 3 | 3 => 6 | 6 => 1 | x => x
      | 3 => match v with | 2 => 5 | 5 => 4 | 4 => 6 | 6 => 2 | x => x
      | 4 => match v with | 3 => 5 | 5 => 0 | 0 => 6 | 6 => 3 | x => x
      | 5 => match v with | 0 => 4 | 4 => 3 | 3 => 2 | 2 => 1 | 1 => 0 | x => x
      | 6 => match v with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | x => x := rfl

private def abPentagonalBipyramidPrev (u v : Fin 7) : Fin 7 :=
  if u.val < 5 then
    abPentagonalBipyramidNext u (abPentagonalBipyramidNext u (abPentagonalBipyramidNext u v))
  else
    abPentagonalBipyramidNext u (abPentagonalBipyramidNext u
      (abPentagonalBipyramidNext u (abPentagonalBipyramidNext u v)))

private lemma abPentagonalBipyramidNext_adj {u v : Fin 7}
    (h : abPentagonalBipyramid.Adj u v) :
    abPentagonalBipyramid.Adj u (abPentagonalBipyramidNext u v) := by
  revert v h
  fin_cases u <;> decide

private lemma abPentagonalBipyramidPrev_adj {u v : Fin 7}
    (h : abPentagonalBipyramid.Adj u v) :
    abPentagonalBipyramid.Adj u (abPentagonalBipyramidPrev u v) := by
  revert v h
  fin_cases u <;> decide

private lemma abPentagonalBipyramidPrev_next (u v : Fin 7) :
    abPentagonalBipyramidPrev u (abPentagonalBipyramidNext u v) = v := by
  revert v
  fin_cases u <;> decide

private lemma abPentagonalBipyramidNext_prev (u v : Fin 7) :
    abPentagonalBipyramidNext u (abPentagonalBipyramidPrev u v) = v := by
  revert v
  fin_cases u <;> decide

private def abPentagonalBipyramidRotPerm : Perm abPentagonalBipyramid.Dart where
  toFun d := ⟨(d.fst, abPentagonalBipyramidNext d.fst d.snd), abPentagonalBipyramidNext_adj d.adj⟩
  invFun d := ⟨(d.fst, abPentagonalBipyramidPrev d.fst d.snd), abPentagonalBipyramidPrev_adj d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (abPentagonalBipyramidPrev_next d.fst d.snd))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (abPentagonalBipyramidNext_prev d.fst d.snd))

private lemma abPentagonalBipyramidNext_reach {u v₁ v₂ : Fin 7}
    (h₁ : abPentagonalBipyramid.Adj u v₁) (h₂ : abPentagonalBipyramid.Adj u v₂) :
    v₂ = v₁ ∨
      v₂ = abPentagonalBipyramidNext u v₁ ∨
      v₂ = abPentagonalBipyramidNext u (abPentagonalBipyramidNext u v₁) ∨
      v₂ = abPentagonalBipyramidNext u
        (abPentagonalBipyramidNext u (abPentagonalBipyramidNext u v₁)) ∨
      v₂ = abPentagonalBipyramidNext u (abPentagonalBipyramidNext u
        (abPentagonalBipyramidNext u (abPentagonalBipyramidNext u v₁))) := by
  revert v₁ v₂ h₁ h₂
  fin_cases u <;> decide

private lemma abPentagonalBipyramidRotPerm_sameCycle_of_fst_eq
    (d₁ d₂ : abPentagonalBipyramid.Dart) (hfst : d₁.fst = d₂.fst) :
    abPentagonalBipyramidRotPerm.SameCycle d₁ d₂ := by
  rcases abPentagonalBipyramidNext_reach d₁.adj (hfst ▸ d₂.adj) with h | h | h | h | h
  · exact ⟨0, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
  · exact ⟨1, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
  · exact ⟨2, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
  · exact ⟨3, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
  · exact ⟨4, Dart.ext _ _ (Prod.ext hfst h.symm)⟩

private lemma minimalPeriod_eq_three_of_cube_of_ne {α : Type*} (σ : Perm α) (x : α)
    (h3 : σ (σ (σ x)) = x) (hne : σ x ≠ x) :
    Function.minimalPeriod σ x = 3 := by
  have hper3 : Function.IsPeriodicPt σ 3 x := h3
  have hle : Function.minimalPeriod σ x ≤ 3 := hper3.minimalPeriod_le (by omega)
  have hpos : 0 < Function.minimalPeriod σ x := hper3.minimalPeriod_pos (by omega)
  set p := Function.minimalPeriod σ x
  have hiter : (σ ^ p) x = x := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
  by_contra hp3
  rcases (by omega : p = 1 ∨ p = 2) with hp | hp
  · rw [hp, pow_one] at hiter; exact hne hiter
  · rw [hp] at hiter
    have h2 : σ (σ x) = x := by
      simpa only [pow_succ, pow_zero, Perm.one_apply, Perm.mul_apply] using hiter
    exact hne ((congrArg σ h2).symm.trans h3)

private lemma minimalPeriod_abPentagonalBipyramidFace (d : abPentagonalBipyramid.Dart) :
    Function.minimalPeriod
      (dartRev abPentagonalBipyramid * abPentagonalBipyramidRotPerm) d = 3 := by
  let F := dartRev abPentagonalBipyramid * abPentagonalBipyramidRotPerm
  have hstep : ∀ x : abPentagonalBipyramid.Dart, F (F (F x)) = x ∧ F x ≠ x := by
    rintro ⟨⟨u, v⟩, h⟩; revert v h; fin_cases u <;> decide
  exact minimalPeriod_eq_three_of_cube_of_ne F d (hstep d).1 (hstep d).2

private lemma three_mul_orbitCount_of_minimalPeriod_three {α : Type*} [Fintype α]
    (σ : Perm α) (hm : ∀ x : α, Function.minimalPeriod σ x = 3) :
    3 * orbitCount σ = Fintype.card α := by
  classical
  let instFintypeQuot : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hpow3 : σ ^ 3 = 1 := Perm.ext fun x ↦ by
    have h := Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [hm x] at h
    simpa only [Perm.coe_pow, Perm.one_apply] using h
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid σ)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x = q).card = 3 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hinj : Function.Injective (fun i : Fin 3 ↦ (σ ^ i.1) x) := fun i j hij ↦
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
        (by rw [hm x]; exact i.2) (by rw [hm x]; exact j.2)
        (by simpa only [Perm.coe_pow] using hij))
    have himg_eq : Finset.univ.filter (fun y : α ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧) =
        Finset.univ.image (fun i : Fin 3 ↦ (σ ^ i.1) x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_image]
      refine ⟨fun hsc ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Perm.SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩⟩
      obtain ⟨z, rfl⟩ := Perm.SameCycle.symm hsc
      have hz0 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
      have hzp : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
      refine ⟨⟨(z % 3).toNat, by omega⟩, ?_⟩
      conv_rhs =>
        rw [← Int.mul_ediv_add_emod z 3, zpow_add, Perm.mul_apply, zpow_mul,
          show (σ ^ (3 : ℤ)) = 1 by exact_mod_cast hpow3, one_zpow, Perm.one_apply]
      rw [← zpow_natCast, Int.toNat_of_nonneg hz0]
    rw [himg_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun q _ ↦ hfib q, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    smul_eq_mul, mul_comm] at hsum
  rw [orbitCount_def, Nat.card_eq_fintype_card, hsum]

private lemma abPentagonalBipyramid_euler_eq_two :
    (orbitCount abPentagonalBipyramidRotPerm : ℤ) +
      orbitCount (dartRev abPentagonalBipyramid) +
      orbitCount (dartRev abPentagonalBipyramid * abPentagonalBipyramidRotPerm) =
      (Nat.card abPentagonalBipyramid.Dart : ℤ) + 2 := by
  let rot := abPentagonalBipyramidRotPerm
  have hnoiso : ∀ v : Fin 7, ∃ w : Fin 7, abPentagonalBipyramid.Adj v w := fun v ↦ by
    fin_cases v <;> first | exact ⟨5, by decide⟩ | exact ⟨0, by decide⟩
  have hsc_iff : ∀ d₁ d₂ : abPentagonalBipyramid.Dart, rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    refine fun d₁ d₂ ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, abPentagonalBipyramidRotPerm_sameCycle_of_fst_eq d₁ d₂⟩
    have hz_fst : ∀ q : ℤ, ∀ x : abPentagonalBipyramid.Dart, ((rot ^ q) x).fst = x.fst := fun q ↦ by
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih]; rfl
      | pred q ih =>
        intro x; rw [zpow_sub_one, Perm.mul_apply, ih]
        exact (congrArg (fun d : abPentagonalBipyramid.Dart ↦ d.fst) (rot.apply_symm_apply x)).symm
    rw [← hz, hz_fst]
  let ev : Quotient (SameCycle.setoid rot) ≃ Fin 7 :=
    { toFun := Quotient.lift (fun d ↦ d.fst) fun _ _ h ↦ (hsc_iff _ _).mp h
      invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc_iff _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  have hV : orbitCount abPentagonalBipyramidRotPerm = 7 := by
    change orbitCount rot = 7; rw [orbitCount_def, Nat.card_congr ev, Nat.card_fin]
  have hDart : Fintype.card abPentagonalBipyramid.Dart = 30 := by
    rw [abPentagonalBipyramid.dart_card_eq_twice_card_edges,
      card_edgeFinset_abPentagonalBipyramid]
  have hDartNat : Nat.card abPentagonalBipyramid.Dart = 30 := by
    rw [Nat.card_eq_fintype_card, hDart]
  have hE : 2 * orbitCount (dartRev abPentagonalBipyramid) = 30 := by
    rw [(dartRev_isPerfectMatching abPentagonalBipyramid).two_mul_orbitCount, hDartNat]
  have hF : 3 * orbitCount (dartRev abPentagonalBipyramid * abPentagonalBipyramidRotPerm) = 30 := by
    rw [three_mul_orbitCount_of_minimalPeriod_three _ minimalPeriod_abPentagonalBipyramidFace,
      hDart]
  omega

/-- Explicit genus-zero `PlanarRotation` on the pentagonal bipyramid `abPentagonalBipyramid`
induced by the cyclic neighbor lists `0:[4,5,1,6]`, `1:[0,5,2,6]`, `2:[1,5,3,6]`, `3:[2,5,4,6]`,
`4:[3,5,0,6]`, `5:[0,4,3,2,1]`, `6:[0,1,2,3,4]`. -/
def abPentagonalBipyramidRotation : PlanarRotation abPentagonalBipyramid where
  rot := abPentagonalBipyramidRotPerm
  fst_rot _ := rfl
  sameCycle_of_fst_eq := abPentagonalBipyramidRotPerm_sameCycle_of_fst_eq
  euler_eq_two := abPentagonalBipyramid_euler_eq_two

/-- Tail vertex of a dart after applying `abPentagonalBipyramidRotation.rot`. -/
@[simp, grind =]
theorem fst_rot_abPentagonalBipyramidRotation (d : abPentagonalBipyramid.Dart) :
    (abPentagonalBipyramidRotation.rot d).fst = d.fst := by rfl

/-- Head vertex of a dart after applying `abPentagonalBipyramidRotation.rot`. -/
@[simp, grind =]
theorem snd_rot_abPentagonalBipyramidRotation (d : abPentagonalBipyramid.Dart) :
    (abPentagonalBipyramidRotation.rot d).snd = abPentagonalBipyramidNext d.fst d.snd := by rfl

/-- Every face of `abPentagonalBipyramidRotation` is a triangle (`IsTriangularRotation`). -/
theorem isTriangularRotation_abPentagonalBipyramidRotation :
    abPentagonalBipyramidRotation.IsTriangularRotation :=
  minimalPeriod_abPentagonalBipyramidFace

/-- The spherical rotation system `abPentagonalBipyramidRotation` has exactly `10` faces. -/
theorem orbitCount_facePerm_abPentagonalBipyramidRotation :
    orbitCount abPentagonalBipyramidRotation.facePerm = 10 := by
  have h := isTriangularRotation_abPentagonalBipyramidRotation.orbitCount_facePerm_add_four
    connected_abPentagonalBipyramid (by simp)
  rw [Nat.card_fin] at h
  omega

/-- The pentagonal bipyramid `abPentagonalBipyramid` is topologically planar. -/
theorem isTopologicallyPlanar_abPentagonalBipyramid :
    abPentagonalBipyramid.IsTopologicallyPlanar :=
  isTriangularRotation_abPentagonalBipyramidRotation.isTopologicallyPlanar
    connected_abPentagonalBipyramid (by simp)

/-- The pentagonal bipyramid `abPentagonalBipyramid` is a maximal planar graph. -/
theorem isMaximalPlanarGraph_abPentagonalBipyramid :
    abPentagonalBipyramid.IsMaximalPlanarGraph :=
  IsMaximalPlanarGraph.of_isTopologicallyPlanar (by simp)
    isTopologicallyPlanar_abPentagonalBipyramid
    (by rw [ncard_edgeSet_abPentagonalBipyramid, Nat.card_fin])

/-! ### 2. General Odd Bipyramids $B_r = C_{2r+1} * \overline{K_2}$ -/

/-- The odd bipyramid $B_r = C_{2r+1} * \overline{K_2}$ on `Fin (2 * r + 3)`: for $r \ge 1$,
vertices `0 .. 2*r` form the odd cycle $C_{2r+1}$ and the two nonadjacent apices `2*r + 1` and
`2*r + 2` are each adjacent to every rim vertex `0 .. 2*r`. -/
@[expose]
def abOddBipyramid (r : ℕ) : SimpleGraph (Fin (2 * r + 3)) where
  Adj u v :=
    u ≠ v ∧
      ((u.val < 2 * r + 1 ∧ v.val < 2 * r + 1 ∧
          ((u.val + 1) % (2 * r + 1) = v.val ∨ (v.val + 1) % (2 * r + 1) = u.val)) ∨
        (u.val < 2 * r + 1 ∧ 2 * r + 1 ≤ v.val) ∨
        (2 * r + 1 ≤ u.val ∧ v.val < 2 * r + 1))
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hu, hv, hcyc⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, hcyc.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `abOddBipyramid`. -/
instance instDecidableRelAbOddBipyramidAdj (r : ℕ) : DecidableRel (abOddBipyramid r).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    u ≠ v ∧
      ((u.val < 2 * r + 1 ∧ v.val < 2 * r + 1 ∧
          ((u.val + 1) % (2 * r + 1) = v.val ∨ (v.val + 1) % (2 * r + 1) = u.val)) ∨
        (u.val < 2 * r + 1 ∧ 2 * r + 1 ≤ v.val) ∨
        (2 * r + 1 ≤ u.val ∧ v.val < 2 * r + 1))

/-- Definitional characterization of `abOddBipyramid`. -/
theorem abOddBipyramid_def (r : ℕ) (u v : Fin (2 * r + 3)) :
    (abOddBipyramid r).Adj u v =
      (u ≠ v ∧
        ((u.val < 2 * r + 1 ∧ v.val < 2 * r + 1 ∧
            ((u.val + 1) % (2 * r + 1) = v.val ∨ (v.val + 1) % (2 * r + 1) = u.val)) ∨
          (u.val < 2 * r + 1 ∧ 2 * r + 1 ≤ v.val) ∨
          (2 * r + 1 ≤ u.val ∧ v.val < 2 * r + 1))) := rfl

/-- Adjacency characterization for `abOddBipyramid`. -/
@[simp, grind =]
theorem abOddBipyramid_adj (r : ℕ) (u v : Fin (2 * r + 3)) :
    (abOddBipyramid r).Adj u v ↔
      u ≠ v ∧
        ((u.val < 2 * r + 1 ∧ v.val < 2 * r + 1 ∧
            ((u.val + 1) % (2 * r + 1) = v.val ∨ (v.val + 1) % (2 * r + 1) = u.val)) ∨
          (u.val < 2 * r + 1 ∧ 2 * r + 1 ≤ v.val) ∨
          (2 * r + 1 ≤ u.val ∧ v.val < 2 * r + 1)) := Iff.rfl

/-- For `1 ≤ r`, the loop-exclusion guard `u ≠ v` in `(abOddBipyramid r).Adj u v` is automatic. -/
theorem abOddBipyramid_adj_of_one_le {r : ℕ} (hr : 1 ≤ r) (u v : Fin (2 * r + 3)) :
    (abOddBipyramid r).Adj u v ↔
      (u.val < 2 * r + 1 ∧ v.val < 2 * r + 1 ∧
          ((u.val + 1) % (2 * r + 1) = v.val ∨ (v.val + 1) % (2 * r + 1) = u.val)) ∨
        (u.val < 2 * r + 1 ∧ 2 * r + 1 ≤ v.val) ∨
        (2 * r + 1 ≤ u.val ∧ v.val < 2 * r + 1) := by
  rw [abOddBipyramid_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have hno (hmod : (u.val + 1) % (2 * r + 1) = u.val) : False := by
    by_cases hlt : u.val + 1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [show u.val + 1 = 2 * r + 1 by omega, Nat.mod_self] at hmod; omega
  rcases h with ⟨_, _, hmod | hmod⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hno hmod
  · exact hno hmod
  · omega
  · omega

/-- At `r = 2`, `abOddBipyramid 2` coincides with `abPentagonalBipyramid`. -/
theorem abOddBipyramid_two_eq : abOddBipyramid 2 = abPentagonalBipyramid := by
  ext u v
  exact abOddBipyramid_adj_of_one_le (r := 2) (by omega) u v

/-- Graph isomorphism identifying `abOddBipyramid 2` with `abPentagonalBipyramid`. -/
@[expose]
def abOddBipyramidTwoIso : abOddBipyramid 2 ≃g abPentagonalBipyramid where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := (abOddBipyramid_adj_of_one_le (r := 2) (by omega) u v).symm

/-- Definitional characterization of `abOddBipyramidTwoIso`. -/
theorem abOddBipyramidTwoIso_def (u : Fin 7) : abOddBipyramidTwoIso u = u := rfl

/-- Evaluation of `abOddBipyramidTwoIso`. -/
@[simp, grind =]
theorem abOddBipyramidTwoIso_apply (u : Fin 7) : abOddBipyramidTwoIso u = u := rfl

/-- Inverse evaluation of `abOddBipyramidTwoIso`. -/
@[simp, grind =]
theorem abOddBipyramidTwoIso_symm_apply (u : Fin 7) : abOddBipyramidTwoIso.symm u = u := rfl

/-- Maximum rim matching $Q_r = \{\{2i, 2i+1\} : 0 \le i < r\}$ of `abOddBipyramid r`. -/
@[expose]
def abOddBipyramidMatching (r : ℕ) : Set (Sym2 (Fin (2 * r + 3))) :=
  Set.range fun i : Fin r ↦
    s((⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)), ⟨2 * i.val + 1, by omega⟩)

/-- Definitional characterization of `abOddBipyramidMatching`. -/
theorem abOddBipyramidMatching_def (r : ℕ) :
    abOddBipyramidMatching r =
      Set.range fun i : Fin r ↦
        s((⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)), ⟨2 * i.val + 1, by omega⟩) := rfl

/-- Membership characterization for `abOddBipyramidMatching`. -/
@[simp, grind =]
theorem mem_abOddBipyramidMatching (r : ℕ) (e : Sym2 (Fin (2 * r + 3))) :
    e ∈ abOddBipyramidMatching r ↔
      ∃ i : Fin r,
        e = s((⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)), ⟨2 * i.val + 1, by omega⟩) := by
  simp only [abOddBipyramidMatching_def, Set.mem_range, eq_comm]

private lemma injective_abOddBipyramidMatchingEdge (r : ℕ) :
    Function.Injective (fun i : Fin r ↦
      s((⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)), ⟨2 * i.val + 1, by omega⟩)) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hv := congrArg Fin.val h1
    exact Fin.ext (by dsimp only at hv; omega)
  · have hv := congrArg Fin.val h1
    dsimp only at hv
    omega

/-- Every edge in `abOddBipyramidMatching r` is an edge of `abOddBipyramid r`. -/
theorem abOddBipyramidMatching_subset_edgeSet (r : ℕ) :
    abOddBipyramidMatching r ⊆ (abOddBipyramid r).edgeSet := by
  rintro _ ⟨i, rfl⟩
  rw [mem_edgeSet, abOddBipyramid_adj]
  refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega, Or.inl ⟨?_, ?_, ?_⟩⟩
  · dsimp only; omega
  · dsimp only; omega
  · left
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)

/-- The maximum rim matching `abOddBipyramidMatching r` has cardinality `r`. -/
theorem ncard_abOddBipyramidMatching (r : ℕ) :
    (abOddBipyramidMatching r).ncard = r := by
  rw [abOddBipyramidMatching_def,
    Set.ncard_range_of_injective (injective_abOddBipyramidMatchingEdge r), Nat.card_fin]

private lemma ncard_abOddBipyramidMatching_induced_eq_card_filter (r : ℕ)
    (S : Finset (Fin (2 * r + 3))) :
    {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ S}.ncard =
      (Finset.univ.filter fun i : Fin r ↦
        (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)) ∈ S ∧
          (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r + 3)) ∈ S).card := by
  let f : Fin r → Sym2 (Fin (2 * r + 3)) := fun i ↦
    s((⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)), ⟨2 * i.val + 1, by omega⟩)
  let M : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦
    (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)) ∈ S ∧
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * r + 3)) ∈ S
  have hset : {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ S} = f '' (M : Set (Fin r)) := by
    ext e
    simp only [Set.mem_ofPred_eq, mem_abOddBipyramidMatching, Set.mem_image, Finset.mem_coe, M,
      Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨i, rfl⟩, hS⟩
      exact ⟨i, ⟨hS _ (Sym2.mem_mk_left _ _), hS _ (Sym2.mem_mk_right _ _)⟩, rfl⟩
    · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
      refine ⟨⟨i, rfl⟩, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact h0
      · exact h1
  rw [hset, Set.ncard_image_of_injective _ (injective_abOddBipyramidMatchingEdge r),
    Set.ncard_coe_finset]

/-- For every subset `S` of `B_r`, the number of induced edges in `abOddBipyramidMatching r` is at
most `S.card`. -/
theorem ncard_abOddBipyramidMatching_induced_le_card (r : ℕ)
    (S : Finset (Fin (2 * r + 3))) :
    {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ S}.ncard ≤ S.card := by
  rw [ncard_abOddBipyramidMatching_induced_eq_card_filter]
  refine Finset.card_le_card_of_injOn
    (fun i : Fin r ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3))) ?_ ?_
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  · intro i _ j _ hij
    have hv := congrArg Fin.val hij
    exact Fin.ext (by dsimp only at hv; omega)

private lemma not_triangle_of_isAcyclic_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).IsAcyclic) {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let a' : S := ⟨a, ha⟩
  let b' : S := ⟨b, hb⟩
  let c' : S := ⟨c, hc⟩
  have hab' : (G.induce S).Adj a' b' := hab
  have hbc' : (G.induce S).Adj b' c' := hbc
  have hca' : (G.induce S).Adj c' a' := hca
  let q : (G.induce S).Walk b' a' := .cons hbc' (.cons hca' .nil)
  have hne_bc : b' ≠ c' := Subtype.coe_ne_coe.mp hbc.ne
  have hne_ba : b' ≠ a' := Subtype.coe_ne_coe.mp hab.ne.symm
  have hne_ca : c' ≠ a' := Subtype.coe_ne_coe.mp hca.ne
  refine hS (.cons hab' q) ((Walk.cons_isCycle_iff q hab').mpr ⟨?_, ?_⟩)
  · rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil]
    grind
  · simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      Sym2.eq_iff]
    grind

private lemma not_four_cycle_of_isAcyclic_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).IsAcyclic) {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let a' : S := ⟨a, ha⟩
  let b' : S := ⟨b, hb⟩
  let c' : S := ⟨c, hc⟩
  let d' : S := ⟨d, hd⟩
  have hab' : (G.induce S).Adj a' b' := hab
  have hbc' : (G.induce S).Adj b' c' := hbc
  have hcd' : (G.induce S).Adj c' d' := hcd
  have hda' : (G.induce S).Adj d' a' := hda
  let q : (G.induce S).Walk b' a' := .cons hbc' (.cons hcd' (.cons hda' .nil))
  have hne_bc : b' ≠ c' := Subtype.coe_ne_coe.mp hbc.ne
  have hne_bd : b' ≠ d' := Subtype.coe_ne_coe.mp hbd
  have hne_ba : b' ≠ a' := Subtype.coe_ne_coe.mp hab.ne.symm
  have hne_cd : c' ≠ d' := Subtype.coe_ne_coe.mp hcd.ne
  have hne_ca : c' ≠ a' := Subtype.coe_ne_coe.mp hac.symm
  have hne_da : d' ≠ a' := Subtype.coe_ne_coe.mp hda.ne
  refine hS (.cons hab' q) ((Walk.cons_isCycle_iff q hab').mpr ⟨?_, ?_⟩)
  · rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil]
    grind
  · simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      Sym2.eq_iff]
    grind

private lemma card_sub_matching_le_of_subset_rim (r : ℕ) (S : Finset (Fin (2 * r + 3)))
    (hrim : ∀ x ∈ S, x.val < 2 * r + 1) :
    S.card - {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ S}.ncard ≤ r + 1 := by
  rw [ncard_abOddBipyramidMatching_induced_eq_card_filter]
  let vOdd : Fin r → Fin (2 * r + 3) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  have hvOdd_inj : Function.Injective vOdd := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    exact Fin.ext (by dsimp only [vOdd] at hv; omega)
  let M : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦
    (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)) ∈ S ∧ vOdd i ∈ S
  let T : Finset (Fin (2 * r + 3)) := M.image vOdd
  have hT_sub : T ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2.2
  have hT_card : T.card = M.card := Finset.card_image_of_injective M hvOdd_inj
  have hsub_eq : S.card - M.card = (S \ T).card := by
    rw [← hT_card, Finset.card_sdiff_of_subset hT_sub]
  rw [hsub_eq]
  let g : Fin (2 * r + 3) → Fin (r + 1) := fun x ↦ ⟨min (x.val / 2) r, by omega⟩
  have hle : (S \ T).card ≤ (Finset.univ : Finset (Fin (r + 1))).card := by
    refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy hxy
    obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy
    have hxlt := hrim x hxS
    have hylt := hrim y hyS
    have hxy_val : x.val / 2 = y.val / 2 := by
      have hv := congrArg Fin.val hxy
      dsimp only [g] at hv
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hv
      exact hv
    by_cases hqr : x.val / 2 = r
    · exact Fin.ext (by omega)
    · have hql : x.val / 2 < r := by omega
      let i : Fin r := ⟨x.val / 2, hql⟩
      by_contra hne
      have hne_val : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      have heven_mem : (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)) ∈ S := by
        rcases (by dsimp only [i]; omega : x.val = 2 * i.val ∨ y.val = 2 * i.val) with hx2 | hy2
        · exact (Fin.ext hx2 : x = ⟨2 * i.val, by omega⟩) ▸ hxS
        · exact (Fin.ext hy2 : y = ⟨2 * i.val, by omega⟩) ▸ hyS
      have hvOdd_eq : x = vOdd i ∨ y = vOdd i := by
        rcases (by dsimp only [i]; omega :
            x.val = 2 * i.val + 1 ∨ y.val = 2 * i.val + 1) with hx2 | hy2
        · exact Or.inl (Fin.ext (by dsimp only [vOdd]; omega))
        · exact Or.inr (Fin.ext (by dsimp only [vOdd]; omega))
      have hodd_mem : vOdd i ∈ S := hvOdd_eq.elim (· ▸ hxS) (· ▸ hyS)
      have hvT : vOdd i ∈ T := Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heven_mem, hodd_mem⟩, rfl⟩
      exact hvOdd_eq.elim (fun h ↦ hxT (h ▸ hvT)) (fun h ↦ hyT (h ▸ hvT))
  simpa only [Finset.card_univ, Fintype.card_fin] using hle

private lemma card_rim_le_of_apex_mem {r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin (2 * r + 3)))
    (hS : ((abOddBipyramid r).induce (S : Set (Fin (2 * r + 3)))).IsAcyclic)
    {p : Fin (2 * r + 3)} (hpS : p ∈ S) (hp_apex : 2 * r + 1 ≤ p.val) :
    (S.filter fun v ↦ v.val < 2 * r + 1).card ≤ r := by
  set Srim : Finset (Fin (2 * r + 3)) := S.filter fun v ↦ v.val < 2 * r + 1
  let rimSucc : Fin (2 * r + 3) → Fin (2 * r + 3) := fun x ↦
    ⟨(x.val + 1) % (2 * r + 1),
      by have := Nat.mod_lt (x.val + 1) (by omega : 0 < 2 * r + 1); omega⟩
  let emb : Fin (2 * r + 1) → Fin (2 * r + 3) := fun i ↦ ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦
    Fin.ext (congrArg (fun x : Fin (2 * r + 3) ↦ x.val) h)
  let rimAll : Finset (Fin (2 * r + 3)) := Finset.univ.image emb
  have hrimAll_card : rimAll.card = 2 * r + 1 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn rimSucc (Srim : Set (Fin (2 * r + 3))) := by
    intro x hx y hy hxy
    have hxlt := (Finset.mem_filter.mp hx).2
    have hylt := (Finset.mem_filter.mp hy).2
    have hv := congrArg Fin.val hxy
    dsimp only [rimSucc] at hv
    by_cases hx1 : x.val + 1 < 2 * r + 1 <;> by_cases hy1 : y.val + 1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv
      exact Fin.ext (by omega)
    · have hy2 : y.val + 1 = 2 * r + 1 := by omega
      rw [Nat.mod_eq_of_lt hx1, hy2, Nat.mod_self] at hv
      omega
    · have hx2 : x.val + 1 = 2 * r + 1 := by omega
      rw [hx2, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hv
      omega
    · exact Fin.ext (by omega)
  have hdisj : Disjoint Srim (Srim.image rimSucc) := by
    rw [Finset.disjoint_left]
    intro y hy himg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp himg
    obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
    have hadj_xy : (abOddBipyramid r).Adj x (rimSucc x) :=
      (abOddBipyramid_adj_of_one_le hr x (rimSucc x)).mpr
        (Or.inl ⟨hxlt, hylt, Or.inl rfl⟩)
    have hadj_yp : (abOddBipyramid r).Adj (rimSucc x) p :=
      (abOddBipyramid_adj_of_one_le hr (rimSucc x) p).mpr
        (Or.inr (Or.inl ⟨hylt, hp_apex⟩))
    have hadj_px : (abOddBipyramid r).Adj p x :=
      (abOddBipyramid_adj_of_one_le hr p x).mpr
        (Or.inr (Or.inr ⟨hp_apex, hxlt⟩))
    exact not_triangle_of_isAcyclic_induce hS hxS hyS hpS hadj_xy hadj_yp hadj_px
  have hsub : Srim ∪ Srim.image rimSucc ⊆ rimAll := by
    intro v hv
    rw [Finset.mem_union] at hv
    have hvlt : v.val < 2 * r + 1 := by
      rcases hv with hv | hv
      · exact (Finset.mem_filter.mp hv).2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        exact Nat.mod_lt (x.val + 1) (by omega)
    exact Finset.mem_image.mpr ⟨⟨v.val, hvlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have h2le : Srim.card + Srim.card ≤ 2 * r + 1 := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      hrimAll_card] at hc
    exact hc
  omega

/-- **Odd-bipyramid obstruction**: for every `r ≥ 2` and every subset `S` inducing an acyclic
subgraph of `abOddBipyramid r`, `S.card - e_{Q_r}(S) ≤ r + 1`. -/
theorem card_sub_ncard_abOddBipyramidMatching_le_of_isAcyclic {r : ℕ} (hr : 2 ≤ r)
    (S : Finset (Fin (2 * r + 3)))
    (hS : ((abOddBipyramid r).induce (S : Set (Fin (2 * r + 3)))).IsAcyclic) :
    S.card - {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ S}.ncard ≤ r + 1 := by
  let p₁ : Fin (2 * r + 3) := ⟨2 * r + 1, by omega⟩
  let p₂ : Fin (2 * r + 3) := ⟨2 * r + 2, by omega⟩
  let Srim : Finset (Fin (2 * r + 3)) := S.filter fun v ↦ v.val < 2 * r + 1
  let Sapex : Finset (Fin (2 * r + 3)) := S.filter fun v ↦ 2 * r + 1 ≤ v.val
  have hpart : S.card = Srim.card + Sapex.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun v ↦ v.val < 2 * r + 1)
    have hneg : (S.filter fun v ↦ ¬ v.val < 2 * r + 1) = Sapex := by
      ext v
      simp only [Finset.mem_filter, Sapex, not_lt]
    rw [hneg] at h
    exact h.symm
  by_cases hp₁ : p₁ ∈ S
  · by_cases hp₂ : p₂ ∈ S
    · -- Case 1: both apices `p₁, p₂` belong to `S`.
      have hrim_le : Srim.card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro x y hx hy
        by_contra hxy
        obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
        have hp_ne : p₁ ≠ p₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [p₁, p₂] at hv; omega
        have hp₁_ge : 2 * r + 1 ≤ p₁.val := le_rfl
        have hp₂_ge : 2 * r + 1 ≤ p₂.val := by dsimp only [p₂]; omega
        have hadj_1x : (abOddBipyramid r).Adj p₁ x :=
          (abOddBipyramid_adj_of_one_le (by omega) p₁ x).mpr (Or.inr (Or.inr ⟨hp₁_ge, hxlt⟩))
        have hadj_x2 : (abOddBipyramid r).Adj x p₂ :=
          (abOddBipyramid_adj_of_one_le (by omega) x p₂).mpr (Or.inr (Or.inl ⟨hxlt, hp₂_ge⟩))
        have hadj_2y : (abOddBipyramid r).Adj p₂ y :=
          (abOddBipyramid_adj_of_one_le (by omega) p₂ y).mpr (Or.inr (Or.inr ⟨hp₂_ge, hylt⟩))
        have hadj_y1 : (abOddBipyramid r).Adj y p₁ :=
          (abOddBipyramid_adj_of_one_le (by omega) y p₁).mpr (Or.inr (Or.inl ⟨hylt, hp₁_ge⟩))
        exact not_four_cycle_of_isAcyclic_induce hS hp₁ hxS hp₂ hyS hp_ne hxy
          hadj_1x hadj_x2 hadj_2y hadj_y1
      have hapex_sub : Sapex ⊆ {p₁, p₂} := fun v hv ↦ by
        have hvge := (Finset.mem_filter.mp hv).2
        have hcases : v.val = 2 * r + 1 ∨ v.val = 2 * r + 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with h1 | h2
        · exact Or.inl (Fin.ext (by dsimp only [p₁]; exact h1))
        · exact Or.inr (Fin.ext (by dsimp only [p₂]; exact h2))
      have hapex_le : Sapex.card ≤ 2 :=
        (Finset.card_le_card hapex_sub).trans (Finset.card_insert_le p₁ {p₂})
      omega
    · -- Case 2a: `p₁ ∈ S` and `p₂ ∉ S` (exactly one apex).
      have hapex_sub : Sapex ⊆ {p₁} := fun v hv ↦ by
        obtain ⟨hvS, hvge⟩ := Finset.mem_filter.mp hv
        rcases (by omega : v.val = 2 * r + 1 ∨ v.val = 2 * r + 2) with h1 | h2
        · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only [p₁]; exact h1))
        · exact (hp₂ ((Fin.ext (by dsimp only [p₂]; exact h2) : v = p₂) ▸ hvS)).elim
      have hrim_le : Srim.card ≤ r := card_rim_le_of_apex_mem (by omega) S hS hp₁ le_rfl
      have hapex_le : Sapex.card ≤ 1 := Finset.card_singleton p₁ ▸ Finset.card_le_card hapex_sub
      omega
  · by_cases hp₂ : p₂ ∈ S
    · -- Case 2b: `p₁ ∉ S` and `p₂ ∈ S` (exactly one apex).
      have hapex_sub : Sapex ⊆ {p₂} := fun v hv ↦ by
        obtain ⟨hvS, hvge⟩ := Finset.mem_filter.mp hv
        rcases (by omega : v.val = 2 * r + 1 ∨ v.val = 2 * r + 2) with h1 | h2
        · exact (hp₁ ((Fin.ext (by dsimp only [p₁]; exact h1) : v = p₁) ▸ hvS)).elim
        · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only [p₂]; exact h2))
      have hrim_le : Srim.card ≤ r :=
        card_rim_le_of_apex_mem (by omega) S hS hp₂ (by dsimp only [p₂]; omega)
      have hapex_le : Sapex.card ≤ 1 := Finset.card_singleton p₂ ▸ Finset.card_le_card hapex_sub
      omega
    · -- Case 3: neither apex belongs to `S`.
      refine card_sub_matching_le_of_subset_rim r S fun v hv ↦ ?_
      by_contra hge
      rcases (by omega : v.val = 2 * r + 1 ∨ v.val = 2 * r + 2) with h1 | h2
      · exact hp₁ ((Fin.ext (by dsimp only [p₁]; exact h1) : v = p₁) ▸ hv)
      · exact hp₂ ((Fin.ext (by dsimp only [p₂]; exact h2) : v = p₂) ▸ hv)

private lemma isAcyclic_of_star {V : Type*} {G : SimpleGraph V} (c : V)
    (hstar : ∀ ⦃x y : V⦄, G.Adj x y → x = c ∨ y = c) : G.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  rcases p with _ | @⟨_, w, _, hvw, p₁⟩
  · simp at hlen
  rcases p₁ with _ | @⟨_, x, _, hwx, p₂⟩
  · simp at hlen
  rcases p₂ with _ | @⟨_, y, _, hxy, p₃⟩
  · simp at hlen
  rcases p₃ with _ | @⟨_, z, _, hyz, p₄⟩
  · rcases hstar hvw with rfl | rfl
    · rcases hstar hwx with rfl | rfl
      · exact hvw.ne rfl
      · exact hxy.ne.symm rfl
    · rcases hstar hxy with rfl | rfl
      · exact hwx.ne.symm rfl
      · exact hvw.ne rfl
  · have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hw_not, hx_not, _, _⟩ := hnd
    have hz_mem : z ∈ p₄.support := p₄.start_mem_support
    have hwy : w ≠ y := fun h ↦ hw_not (Or.inr (Or.inl h))
    have hwz : w ≠ z := fun h ↦ hw_not (Or.inr (Or.inr (h ▸ hz_mem)))
    have hxy_ne : x ≠ y := hxy.ne
    have hxz : x ≠ z := fun h ↦ hx_not (Or.inr (h ▸ hz_mem))
    rcases hstar hwx with rfl | rfl <;> rcases hstar hyz with rfl | rfl
    · exact hwy rfl
    · exact hwz rfl
    · exact hxy_ne rfl
    · exact hxz rfl

/-- Extremal induced-forest witness $\{2i : 0 \le i < r\} \cup \{2r + 1\}$ in `abOddBipyramid r`,
attaining order `r + 1` with zero edges from `abOddBipyramidMatching r`. -/
@[expose]
def abOddBipyramidWitness (r : ℕ) : Finset (Fin (2 * r + 3)) :=
  insert ⟨2 * r + 1, by omega⟩
    (Finset.univ.image fun i : Fin r ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3)))

/-- Definitional characterization of `abOddBipyramidWitness`. -/
theorem abOddBipyramidWitness_def (r : ℕ) :
    abOddBipyramidWitness r =
      insert ⟨2 * r + 1, by omega⟩
        (Finset.univ.image fun i : Fin r ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * r + 3))) := rfl

/-- Membership characterization for `abOddBipyramidWitness`. -/
@[simp, grind =]
theorem mem_abOddBipyramidWitness (r : ℕ) (v : Fin (2 * r + 3)) :
    v ∈ abOddBipyramidWitness r ↔
      v = ⟨2 * r + 1, by omega⟩ ∨
        ∃ i : Fin r, v = ⟨2 * i.val, by omega⟩ := by
  simp only [abOddBipyramidWitness_def, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and, eq_comm]

/-- The witness `abOddBipyramidWitness r` has cardinality `r + 1`. -/
theorem card_abOddBipyramidWitness (r : ℕ) :
    (abOddBipyramidWitness r).card = r + 1 := by
  let emb : Fin r → Fin (2 * r + 3) := fun i ↦ ⟨2 * i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ by
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp only [emb] at hv; omega)
  rw [abOddBipyramidWitness_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  dsimp only at hv
  omega

/-- The subgraph of `abOddBipyramid r` induced by `abOddBipyramidWitness r` is acyclic. -/
theorem isAcyclic_induce_abOddBipyramidWitness (r : ℕ) :
    ((abOddBipyramid r).induce
      (abOddBipyramidWitness r : Set (Fin (2 * r + 3)))).IsAcyclic := by
  let c : (abOddBipyramidWitness r : Set (Fin (2 * r + 3))) :=
    ⟨⟨2 * r + 1, by omega⟩, (mem_abOddBipyramidWitness r _).mpr (Or.inl rfl)⟩
  refine isAcyclic_of_star c fun x y hxy ↦ ?_
  have hx := (mem_abOddBipyramidWitness r x.1).mp x.2
  have hy := (mem_abOddBipyramidWitness r y.1).mp y.2
  rcases hx with hx | ⟨i, hx⟩
  · exact Or.inl (Subtype.ext hx)
  rcases hy with hy | ⟨j, hy⟩
  · exact Or.inr (Subtype.ext hy)
  exfalso
  change (abOddBipyramid r).Adj x.1 y.1 at hxy
  rw [abOddBipyramid_adj, hx, hy] at hxy
  rcases hxy.2 with ⟨_, _, hmod | hmod⟩ | ⟨_, hge⟩ | ⟨hge, _⟩
  · dsimp only at hmod
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · dsimp only at hmod
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · dsimp only at hge; omega
  · dsimp only at hge; omega

/-- The witness `abOddBipyramidWitness r` induces zero edges of `abOddBipyramidMatching r`. -/
theorem ncard_abOddBipyramidMatching_abOddBipyramidWitness (r : ℕ) :
    {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ abOddBipyramidWitness r}.ncard = 0 := by
  rw [ncard_abOddBipyramidMatching_induced_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _ ⟨_, hodd⟩
  rw [mem_abOddBipyramidWitness] at hodd
  rcases hodd with h | ⟨j, h⟩
  · have hv := congrArg Fin.val h; dsimp only at hv; omega
  · have hv := congrArg Fin.val h; dsimp only at hv; omega

/-- Attainment of `r + 1` for the odd-bipyramid obstruction on `abOddBipyramidWitness r`. -/
theorem card_sub_ncard_abOddBipyramidMatching_abOddBipyramidWitness (r : ℕ) :
    (abOddBipyramidWitness r).card -
      {e ∈ abOddBipyramidMatching r | ∀ v ∈ e, v ∈ abOddBipyramidWitness r}.ncard = r + 1 := by
  rw [card_abOddBipyramidWitness, ncard_abOddBipyramidMatching_abOddBipyramidWitness, Nat.sub_zero]

/-- Algebraic decomposition $(7r + 1)/(14r + 3) = 1/2 - 1/(2(14r + 3))$ for the induced-forest
ratio of the substituted odd bipyramid $X(B_r, Q_r)$. -/
theorem abOddBipyramid_ratio_eq_half_sub (r : ℕ) :
    (7 * (r : ℝ) + 1) / (14 * (r : ℝ) + 3) =
      1 / 2 - 1 / (2 * (14 * (r : ℝ) + 3)) := by
  have hpos : (0 : ℝ) < 14 * (r : ℝ) + 3 := by positivity
  field_simp [hpos.ne']
  ring

/-- For every `r ≥ 2`, the induced-forest ratio $(7r + 1)/(14r + 3)$ of the substituted odd
bipyramid is at least $15/31$. -/
theorem fifteen_div_thirtyOne_le_abOddBipyramid_ratio {r : ℕ} (hr : 2 ≤ r) :
    (15 : ℝ) / 31 ≤ (7 * (r : ℝ) + 1) / (14 * (r : ℝ) + 3) := by
  have hpos : (0 : ℝ) < 14 * (r : ℝ) + 3 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  have hr' : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  linarith

/-- The induced-forest ratio $(7r + 1)/(14r + 3)$ equals $15/31$ if and only if $r = 2$. -/
theorem abOddBipyramid_ratio_eq_fifteen_div_thirtyOne_iff (r : ℕ) :
    (7 * (r : ℝ) + 1) / (14 * (r : ℝ) + 3) = (15 : ℝ) / 31 ↔ r = 2 := by
  have hpos : (0 : ℝ) < 14 * (r : ℝ) + 3 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  constructor
  · intro h
    have hr' : (r : ℝ) = 2 := by linarith
    exact_mod_cast hr'
  · rintro rfl
    norm_num

/-- Strict inequality $15/31 < (7r + 1)/(14r + 3)$ for every odd bipyramid index $r > 2$. -/
theorem fifteen_div_thirtyOne_lt_abOddBipyramid_ratio_of_two_lt {r : ℕ} (hr : 2 < r) :
    (15 : ℝ) / 31 < (7 * (r : ℝ) + 1) / (14 * (r : ℝ) + 3) := by
  have hpos : (0 : ℝ) < 14 * (r : ℝ) + 3 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  have hr' : (2 : ℝ) < (r : ℝ) := Nat.ofNat_lt_cast.mpr hr
  linarith

/-! ### 3. Decorated Matching $Q = \{01, 23\}$ and Pentagonal-Bipyramid Obstruction -/

/-- The decorated two-edge rim matching $Q = \{01, 23\}$ on `abPentagonalBipyramid`. -/
@[expose]
def abBipyramidDecorated : Set (Sym2 (Fin 7)) :=
  {s(0, 1), s(2, 3)}

/-- Definitional characterization of `abBipyramidDecorated`. -/
theorem abBipyramidDecorated_def :
    abBipyramidDecorated = {s((0 : Fin 7), 1), s(2, 3)} := rfl

/-- Membership characterization for `abBipyramidDecorated`. -/
@[simp, grind =]
theorem mem_abBipyramidDecorated (e : Sym2 (Fin 7)) :
    e ∈ abBipyramidDecorated ↔ e = s(0, 1) ∨ e = s(2, 3) := by
  simp only [abBipyramidDecorated_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- At `r = 2`, `abOddBipyramidMatching 2` coincides with `abBipyramidDecorated`. -/
theorem abOddBipyramidMatching_two :
    abOddBipyramidMatching 2 = abBipyramidDecorated := by
  ext e
  rw [mem_abOddBipyramidMatching, mem_abBipyramidDecorated]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Both edges in `abBipyramidDecorated` belong to `abPentagonalBipyramid.edgeSet`. -/
theorem abBipyramidDecorated_subset_edgeSet :
    abBipyramidDecorated ⊆ abPentagonalBipyramid.edgeSet := by
  rw [← abOddBipyramidMatching_two, ← abOddBipyramid_two_eq]
  exact abOddBipyramidMatching_subset_edgeSet 2

/-- The decorated matching `abBipyramidDecorated` has cardinality `2`. -/
theorem ncard_abBipyramidDecorated : abBipyramidDecorated.ncard = 2 := by
  rw [← abOddBipyramidMatching_two, ncard_abOddBipyramidMatching]

/-- The induced-forest penalty functional
$\phi(S) = |S| - \mathbf{1}_{\{0,1\} \subseteq S} - \mathbf{1}_{\{2,3\} \subseteq S}$ on vertex
subsets of `abPentagonalBipyramid`. -/
@[expose]
def abBipyramidPhi (S : Finset (Fin 7)) : ℕ :=
  S.card - (if (0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S then 1 else 0) -
    (if (2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S then 1 else 0)

/-- Definitional characterization of `abBipyramidPhi`. -/
theorem abBipyramidPhi_def (S : Finset (Fin 7)) :
    abBipyramidPhi S =
      S.card - (if (0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S then 1 else 0) -
        (if (2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S then 1 else 0) := rfl

private lemma ncard_abBipyramidDecorated_induced_eq_add (S : Finset (Fin 7)) :
    {e ∈ abBipyramidDecorated | ∀ v ∈ e, v ∈ S}.ncard =
      (if (0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S then 1 else 0) +
        (if (2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S then 1 else 0) := by
  rw [← abOddBipyramidMatching_two]
  have h := ncard_abOddBipyramidMatching_induced_eq_card_filter 2 S
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, huniv, Finset.filter_insert, Finset.filter_singleton]
  change ((if ((0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S) then
      insert (0 : Fin 2)
        (if ((2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S) then {(1 : Fin 2)} else ∅)
    else
      if ((2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S) then {(1 : Fin 2)} else ∅) : Finset (Fin 2)).card = _
  split_ifs <;> decide

/-- For every `S : Finset (Fin 7)`, the number of `abBipyramidDecorated` edges induced by `S` is at
most `S.card`. -/
theorem ncard_abBipyramidDecorated_induced_le_card (S : Finset (Fin 7)) :
    {e ∈ abBipyramidDecorated | ∀ v ∈ e, v ∈ S}.ncard ≤ S.card := by
  rw [← abOddBipyramidMatching_two]
  exact ncard_abOddBipyramidMatching_induced_le_card 2 S

/-- Equivalence between `abBipyramidPhi S` and `S.card - e_Q(S)`. -/
theorem abBipyramidPhi_eq_card_sub_ncard (S : Finset (Fin 7)) :
    abBipyramidPhi S = S.card - {e ∈ abBipyramidDecorated | ∀ v ∈ e, v ∈ S}.ncard := by
  rw [abBipyramidPhi_def, ncard_abBipyramidDecorated_induced_eq_add, Nat.sub_sub]

/-- Integer-cast identity `(abBipyramidPhi S : ℤ) = (S.card : ℤ) - (e_Q(S) : ℤ)`. -/
theorem coe_abBipyramidPhi (S : Finset (Fin 7)) :
    (abBipyramidPhi S : ℤ) =
      (S.card : ℤ) - ({e ∈ abBipyramidDecorated | ∀ v ∈ e, v ∈ S}.ncard : ℤ) := by
  rw [abBipyramidPhi_eq_card_sub_ncard,
    Nat.cast_sub (ncard_abBipyramidDecorated_induced_le_card S)]

/-- **Pentagonal-bipyramid obstruction**: if the subgraph of `abPentagonalBipyramid` induced by
`S` is acyclic, then `abBipyramidPhi S ≤ 3`. -/
theorem abBipyramidPhi_le_three_of_isAcyclic (S : Finset (Fin 7))
    (hS : (abPentagonalBipyramid.induce (S : Set (Fin 7))).IsAcyclic) :
    abBipyramidPhi S ≤ 3 := by
  rw [abBipyramidPhi_eq_card_sub_ncard, ← abOddBipyramidMatching_two]
  rw [← abOddBipyramid_two_eq] at hS
  exact card_sub_ncard_abOddBipyramidMatching_le_of_isAcyclic (le_refl 2) S hS

/-- Extremal induced-forest witness $S = \{0, 2, 5\}$ on `abPentagonalBipyramid`, inducing a
two-edge path and attaining $\phi(S) = 3$. -/
@[expose]
def abBipyramidWitness : Finset (Fin 7) :=
  {0, 2, 5}

/-- Definitional characterization of `abBipyramidWitness`. -/
theorem abBipyramidWitness_def : abBipyramidWitness = {(0 : Fin 7), 2, 5} := rfl

/-- Membership characterization for `abBipyramidWitness`. -/
@[simp, grind =]
theorem mem_abBipyramidWitness (v : Fin 7) :
    v ∈ abBipyramidWitness ↔ v = 0 ∨ v = 2 ∨ v = 5 := by
  simp only [abBipyramidWitness_def, Finset.mem_insert, Finset.mem_singleton]

/-- Cardinality of `abBipyramidWitness`. -/
theorem card_abBipyramidWitness : abBipyramidWitness.card = 3 := by
  decide

/-- At `r = 2`, `abOddBipyramidWitness 2` coincides with `abBipyramidWitness`. -/
theorem abOddBipyramidWitness_two : abOddBipyramidWitness 2 = abBipyramidWitness := by
  ext v
  rw [mem_abOddBipyramidWitness, mem_abBipyramidWitness]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl

/-- The subgraph of `abPentagonalBipyramid` induced by `abBipyramidWitness = {0, 2, 5}` is
acyclic. -/
theorem isAcyclic_induce_abBipyramidWitness :
    (abPentagonalBipyramid.induce (abBipyramidWitness : Set (Fin 7))).IsAcyclic := by
  rw [← abOddBipyramid_two_eq, ← abOddBipyramidWitness_two]
  exact isAcyclic_induce_abOddBipyramidWitness 2

/-- The witness `abBipyramidWitness = {0, 2, 5}` attains `abBipyramidPhi abBipyramidWitness = 3`. -/
theorem abBipyramidPhi_abBipyramidWitness : abBipyramidPhi abBipyramidWitness = 3 := by
  decide

end Papers.arxiv_2608_17350
