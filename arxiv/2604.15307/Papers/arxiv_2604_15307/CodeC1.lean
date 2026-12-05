module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.PeriodicWitness
public import Papers.arxiv_2604_15307.DoublingTower

/-!
# Representative APM-LDPC Code `C_1` (`P = 216, n = 2592`)

Concrete instantiation and upper-bound witness verifications for the representative `(3, 12)`
affine-permutation-matrix (APM) CSS code `C_1` (`P = 216, n = 2592, k = 1300`) from Section 7 of
Kenta Kasai, *Heuristic Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC
Codes* (`arXiv:2604.15307v1`), proved under standard Lean axioms.

## Main declarations

* Code parameters, CSS decomposition, orthogonality, ranks, and girth `8`:
  `codeC1Family`, `codeC1Family_params`, `codeC1`, `codeC1_def`, `codeC1_orthog`,
  `codeC1_codeX_euclideanDual_le_codeZ`, `codeC1_codeZ_euclideanDual_le_codeX`,
  `codeC1_psi_three_ne_zero`, `codeC1_HX_rank`, `codeC1_HZ_rank`, `codeC1_logical_dim`,
  `codeC1_HX_girth`, `codeC1_HZ_girth`.
* Cycle-`8`-connected ETS upper bound (`d_X \le 10`):
  `c1ETSSupport`, `c1ETS_isCycle8ConnectedETS`, `c1ETS_not_mem_rowSpace_HX`, `codeC1_distX_le_ten`.
* Printed weight-`10` decoder-residual support and pure-`X` certification:
  `c1Ex78Support`, `c1Ex78_mulVec_HX_four`, `c1Ex78_mulVec_HX_ne_zero`, `c1Ex78_not_mem_codeX`,
  `c1Ex78_repaired_pureX_residual`.
* Latent `Z`-side codeword witness (`d_Z^{(\mathrm{lat})} \le 24`, `d_Z \le 24`):
  `c1ZLatWitness`, `c1ZLatWitness_def`, `codeC1_distZ_le_twenty_four`.

## Source correspondence

* Table 1 (`\label{tab:p768-apm-en}`, `ub_en.tex` lines 1323--1326):
  affine parameters `(a, b)` for `C_1` (`P = 216`) in `codeC1Family`, `codeC1`, and `codeC1_orthog`.
* Example 7.7 (`\label{ex:ub4-small-en}`, `ub_en.tex` lines 1609--1654) and Table 2
  (`\label{tab:p768-representative-en}`, `ub_en.tex` line 1712):
  `n = 2592`, `\mathrm{rank}(H_X) = \mathrm{rank}(H_Z) = 646`, `k = 1300`, girth-`8`
  certificates, cycle-`8`-connected `(10, 0)` ETS witness `c1ETSSupport`,
  `c1ETS_isCycle8ConnectedETS`, `c1ETS_not_mem_rowSpace_HX`, and `codeC1_distX_le_ten`.
* Example 7.8 (`ub_en.tex` lines 1656--1688) and Table 2 (`ub_en.tex` line 1713):
  printed residual support `c1Ex78Support` (`c1Ex78_mulVec_HX_four`, `c1Ex78_mulVec_HX_ne_zero`,
  `c1Ex78_not_mem_codeX`, `c1Ex78_repaired_pureX_residual`) and genuine `Z`-side latent witness
  `c1ZLatWitness` (`codeC1_distZ_le_twenty_four`).

## Formalization Notes

* In Example 7.8 (`arXiv:2604.15307v1`, `ub_en.tex` lines 1670--1678), the printed weight-`10`
  residual support `S_{7.8}` for `C_1` is claimed to be a pure `Z`-type residual in
  `\mathrm{Ker}(H_X) \setminus \mathrm{Row}(H_Z)` certifying `d_Z \le 10`. Direct evaluation
  shows `(H_X \mathbf{1}_{S_{7.8}}^{\mathsf T})_4 = 1 \ne 0` (`c1Ex78_mulVec_HX_four`), so
  `\mathbf{1}_{S_{7.8}} \notin \mathrm{Ker}(H_X)` (`c1Ex78_not_mem_codeX`); instead it satisfies
  `H_Z \mathbf{1}_{S_{7.8}}^{\mathsf T} = 0` and
  `\mathbf{1}_{S_{7.8}} \notin \mathrm{Row}(H_X)`, certifying `d_X \le 10` as a pure-`X`
  decoder-failure residual (`c1Ex78_repaired_pureX_residual`).
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Code `C_1` affine parameters and CSS orthogonality (Table 1) -/

private def c1AF : Fin 6 → ℕ | 0 => 73 | 1 => 199 | 2 => 181 | 3 => 127 | 4 => 199 | _ => 181
private def c1BF : Fin 6 → ℕ | 0 => 87 | 1 => 75 | 2 => 24 | 3 => 213 | 4 => 75 | _ => 186
private def c1AG : Fin 6 → ℕ | 0 => 97 | 1 => 73 | 2 => 25 | 3 => 13 | 4 => 73 | _ => 25
private def c1BG : Fin 6 → ℕ | 0 => 188 | 1 => 204 | 2 => 140 | 3 => 154 | 4 => 168 | _ => 68
private def c1AFInv : Fin 6 → ℕ | 0 => 145 | 1 => 127 | 2 => 37 | 3 => 199 | 4 => 127 | _ => 37
private def c1AGInv : Fin 6 → ℕ | 0 => 49 | 1 => 145 | 2 => 121 | 3 => 133 | 4 => 145 | _ => 121

/-- Affine APM data (`M = 6, P = 216`) for the representative `(3, 12)` code `C_1`. -/
def codeC1Family : AffineAPMFamily 6 216 :=
  mkAff6 216 c1AF c1AFInv c1BF c1AG c1AGInv c1BG (by decide) (by decide)

private lemma c1_spec : ∀ u : Fin 6,
    (codeC1Family.aF (u.val : ZMod 6) : ZMod 216).val = c1AF u ∧
    (codeC1Family.bF (u.val : ZMod 6)).val = c1BF u ∧
    (codeC1Family.aG (u.val : ZMod 6) : ZMod 216).val = c1AG u ∧
    (codeC1Family.bG (u.val : ZMod 6)).val = c1BG u :=
  mkAff6_spec c1AF c1AFInv c1BF c1AG c1AGInv c1BG (by decide) (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC1Family`. -/
theorem codeC1Family_params (u : Fin 6) :
    (codeC1Family.aF (u.val : ZMod 6) : ZMod 216).val =
      (match u.val with | 0 => 73 | 1 => 199 | 2 => 181 | 3 => 127 | 4 => 199 | _ => 181) ∧
    (codeC1Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 87 | 1 => 75 | 2 => 24 | 3 => 213 | 4 => 75 | _ => 186) ∧
    (codeC1Family.aG (u.val : ZMod 6) : ZMod 216).val =
      (match u.val with | 0 => 97 | 1 => 73 | 2 => 25 | 3 => 13 | 4 => 73 | _ => 25) ∧
    (codeC1Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 188 | 1 => 204 | 2 => 140 | 3 => 154 | 4 => 168 | _ => 68) := by
  fin_cases u <;> exact c1_spec _

/-- The `2592`-qubit CSS decomposition of `C_1` with `J = 3` active row blocks. -/
def codeC1 :
    CSSDecomposition (3 * 216) ((6 - 3) * 216) (3 * 216) ((6 - 3) * 216) (2 * 6 * 216) :=
  codeC1Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC1`. -/
theorem codeC1_def :
    codeC1 = codeC1Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  unfold codeC1
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_1`. -/
theorem codeC1_orthog : codeC1.HX * codeC1.HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog codeC1Family (by decide)

/-- Stabilizer inclusion `C_X^\perp \le C_Z` for `C_1`. -/
theorem codeC1_codeX_euclideanDual_le_codeZ : codeC1.codeX.euclideanDual ≤ codeC1.codeZ :=
  codeC1.codeX_euclideanDual_le_codeZ_iff.mpr codeC1_orthog

/-- Stabilizer inclusion `C_Z^\perp \le C_X` for `C_1`. -/
theorem codeC1_codeZ_euclideanDual_le_codeX : codeC1.codeZ.euclideanDual ≤ codeC1.codeX :=
  codeC1.codeZ_euclideanDual_le_codeX_iff.mpr codeC1_orthog

/-- The latent mixed product `\Psi_3` of `C_1` is nonzero (witnessed at `(0, 97)`). -/
theorem codeC1_psi_three_ne_zero : codeC1Family.toAPMFamily.psi 3 ≠ 0 := by
  intro hz
  have hxy := congrFun (congrFun hz 0) 97
  rw [affinePsi_apply, Matrix.zero_apply] at hxy
  exact absurd hxy (by decide)

/-! ### Cycle-`8` ETS upper bound `d_X \le 10` on `C_1` (Example 7.7) -/

private def c1Var (c : Fin (2 * 6)) (t : Fin 216) : Fin (2 * 6 * 216) := mkCoord 216 c t
private def c1Chk (i : Fin 3) (r : Fin 216) : Fin (3 * 216) := mkActRow 3 216 i r

private def c1ETSList : List (Fin (2 * 6 * 216)) :=
  [c1Var 0 0, c1Var 1 110, c1Var 2 76, c1Var 3 72, c1Var 4 192,
   c1Var 5 40, c1Var 7 195, c1Var 8 90, c1Var 10 123, c1Var 11 180]

/-- Weight-`10` qubit support on `C_1` forming a connected union of four `8`-cycles in `H_Z`. -/
def c1ETSSupport : Finset (Fin (2 * 6 * 216)) := c1ETSList.toFinset

private lemma c1_quot1_eq : codeC1Family.quotient 1 216 (one_mul 216).symm = codeC1Family := by
  ext u <;> simp only [AffineAPMFamily.quotient_aF, AffineAPMFamily.quotient_bF,
    AffineAPMFamily.quotient_aG, AffineAPMFamily.quotient_bG,
    zmod_cast_eq_natCast (one_mul 216).symm, ZMod.natCast_zmod_val]

private lemma c1HZ_vc (v : Fin (2 * 6 * 216)) (c : Fin (3 * 216))
    (h : c.modNat.val = evalNatHZ 216 216 c1AF c1BF c1AG c1BG c.divNat.val v.val) :
    (tannerGraph codeC1.HZ).Adj (.inr v) (.inl c) := by
  refine (affineHZ_eq_one_iff_evalHZNbVal codeC1Family 3 (by decide) c v).mpr (Fin.ext ?_)
  have hev := evalHZNbVal_quot_val codeC1Family (m := 1) (Q := 216) (one_mul 216).symm
    c1AF c1BF c1AG c1BG c1_spec c.divNat v
  rw [c1_quot1_eq] at hev
  exact h.trans hev.symm

private lemma c1HZ_cv (c : Fin (3 * 216)) (v : Fin (2 * 6 * 216))
    (h : c.modNat.val = evalNatHZ 216 216 c1AF c1BF c1AG c1BG c.divNat.val v.val) :
    (tannerGraph codeC1.HZ).Adj (.inl c) (.inr v) :=
  (tannerGraph_adj_inl_inr codeC1.HZ c v).mpr
    ((tannerGraph_adj_inr_inl codeC1.HZ v c).mp (c1HZ_vc v c h))

private def mkC1HZCycle8 (v₀ : Fin (2 * 6 * 216)) (c₀ : Fin (3 * 216))
    (v₁ : Fin (2 * 6 * 216)) (c₁ : Fin (3 * 216)) (v₂ : Fin (2 * 6 * 216))
    (c₂ : Fin (3 * 216)) (v₃ : Fin (2 * 6 * 216)) (c₃ : Fin (3 * 216))
    (h : [((c₀, v₀), 0), ((c₀, v₁), 0), ((c₁, v₁), 0), ((c₁, v₂), 0), ((c₂, v₂), 0),
          ((c₂, v₃), 0), ((c₃, v₃), 0), ((c₃, v₀), 0)].all (fun p ↦ decide (p.1.1.modNat.val =
      evalNatHZ 216 216 c1AF c1BF c1AG c1BG p.1.1.divNat.val p.1.2.val)) = true) :
    (tannerGraph codeC1.HZ).Walk (.inr v₀) (.inr v₀) :=
  have g := fun (c : Fin (3 * 216)) (v : Fin (2 * 6 * 216)) hc ↦
    of_decide_eq_true (List.all_eq_true.mp h ((c, v), 0) hc)
  mkCycle8 codeC1.HZ (.inr v₀) (.inl c₀) (.inr v₁) (.inl c₁)
    (.inr v₂) (.inl c₂) (.inr v₃) (.inl c₃)
    (c1HZ_vc _ _ (g _ _ (by simp))) (c1HZ_cv _ _ (g _ _ (by simp)))
    (c1HZ_vc _ _ (g _ _ (by simp))) (c1HZ_cv _ _ (g _ _ (by simp)))
    (c1HZ_vc _ _ (g _ _ (by simp))) (c1HZ_cv _ _ (g _ _ (by simp)))
    (c1HZ_vc _ _ (g _ _ (by simp))) (c1HZ_cv _ _ (g _ _ (by simp)))

private def c1ETSCycleStart : Fin 4 → Fin (3 * 216) ⊕ Fin (2 * 6 * 216)
  | ⟨0, _⟩ => .inr (c1Var 0 0)
  | ⟨1, _⟩ => .inr (c1Var 1 110)
  | ⟨2, _⟩ => .inr (c1Var 2 76)
  | _ => .inr (c1Var 7 195)

private def c1ETSCycle : ∀ t : Fin 4, (tannerGraph codeC1.HZ).Walk (c1ETSCycleStart t)
    (c1ETSCycleStart t)
  | ⟨0, _⟩ => mkC1HZCycle8 (c1Var 0 0) (c1Chk 0 188) (c1Var 4 192) (c1Chk 1 58)
      (c1Var 1 110) (c1Chk 0 10) (c1Var 3 72) (c1Chk 2 140) (by decide)
  | ⟨1, _⟩ => mkC1HZCycle8 (c1Var 1 110) (c1Chk 0 10) (c1Var 3 72) (c1Chk 1 24)
      (c1Var 2 76) (c1Chk 0 100) (c1Var 5 40) (c1Chk 2 26) (by decide)
  | ⟨2, _⟩ => mkC1HZCycle8 (c1Var 2 76) (c1Chk 0 100) (c1Var 5 40) (c1Chk 1 60)
      (c1Var 8 90) (c1Chk 0 57) (c1Var 7 195) (c1Chk 2 0) (by decide)
  | ⟨3, _⟩ => mkC1HZCycle8 (c1Var 7 195) (c1Chk 0 57) (c1Var 8 90) (c1Chk 2 177)
      (c1Var 11 180) (c1Chk 0 39) (c1Var 10 123) (c1Chk 1 66) (by decide)

private lemma c1ETSCycle_vars (t : Fin 4) (v : Fin (2 * 6 * 216)) :
    Sum.inr v ∈ (c1ETSCycle t).support ↔ v ∈ match t with
      | ⟨0, _⟩ => [c1Var 0 0, c1Var 4 192, c1Var 1 110, c1Var 3 72]
      | ⟨1, _⟩ => [c1Var 1 110, c1Var 3 72, c1Var 2 76, c1Var 5 40]
      | ⟨2, _⟩ => [c1Var 2 76, c1Var 5 40, c1Var 8 90, c1Var 7 195]
      | ⟨3, _⟩ => [c1Var 7 195, c1Var 8 90, c1Var 11 180, c1Var 10 123] := by
  fin_cases t <;> exact inr_mem_mkCycle8_support_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v

/-- The `10`-coordinate support `c1ETSSupport` is a cycle-`8`-connected elementary trapping set of
type `(10, 0)` in the active `Z` parity-check matrix of `C_1`. -/
theorem c1ETS_isCycle8ConnectedETS : IsCycle8ConnectedETS codeC1.HZ 10 0 c1ETSSupport := by
  have hnodup : c1ETSList.Nodup := by decide
  have hq := hz_deg2_of_evalNatHZ codeC1Family (m := 1) (Q := 216) (one_mul 216).symm
    c1AF c1BF c1AG c1BG c1_spec c1ETSList hnodup (by decide)
  rw [c1_quot1_eq] at hq
  obtain ⟨hdeg2, hbd, _⟩ := hq
  have hcyc : ∀ t : Fin 4, (c1ETSCycle t).IsCycle ∧ (c1ETSCycle t).length = 8 := fun t ↦ by
    fin_cases t <;>
      exact isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  have hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ 3),
      ∃ u, u ∈ (c1ETSCycle ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin 4, j.val ≤ t ∧ u ∈ (c1ETSCycle j).support := fun t ht ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht2 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht2 with ht1 | rfl
      · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht1
        exact ⟨.inr (c1Var 1 110), (c1ETSCycle_vars 1 _).mpr (by decide),
          ⟨0, le_rfl, (c1ETSCycle_vars 0 _).mpr (by decide)⟩⟩
      · exact ⟨.inr (c1Var 2 76), (c1ETSCycle_vars 2 _).mpr (by decide),
          ⟨1, le_rfl, (c1ETSCycle_vars 1 _).mpr (by decide)⟩⟩
    · exact ⟨.inr (c1Var 7 195), (c1ETSCycle_vars 3 _).mpr (by decide),
        ⟨2, le_rfl, (c1ETSCycle_vars 2 _).mpr (by decide)⟩⟩
  have hSdef : c1ETSSupport =
      Finset.univ.filter fun v ↦ ∃ t : Fin 4, Sum.inr v ∈ (c1ETSCycle t).support := by
    ext v
    simp only [c1ETSSupport, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false, c1ETSCycle_vars]
    change v ∈ c1ETSList ↔ v ∈ [c1Var 0 0, c1Var 4 192, c1Var 1 110, c1Var 3 72] ∨
      v ∈ [c1Var 1 110, c1Var 3 72, c1Var 2 76, c1Var 5 40] ∨
      v ∈ [c1Var 2 76, c1Var 5 40, c1Var 8 90, c1Var 7 195] ∨
      v ∈ [c1Var 7 195, c1Var 8 90, c1Var 11 180, c1Var 10 123]
    constructor <;> simp only [c1ETSList, List.mem_cons, List.not_mem_nil, or_false]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact (by decide)
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> decide
  have hconn := connected_tannerSubgraph_of_cycles codeC1.HZ c1ETSSupport
    c1ETSCycleStart c1ETSCycle (fun t ↦ (hcyc t).1.not_nil) hoverlap hSdef
  rw [isCycle8ConnectedETS_def, isETS_def]
  refine ⟨⟨by rw [c1ETSSupport, List.toFinset_card_of_nodup hnodup]; rfl, ?_,
    fun c hc ↦ Or.inr (hdeg2 c hc), hconn⟩,
    3, c1ETSCycleStart, c1ETSCycle, hcyc, hoverlap, hSdef⟩
  change (oddBoundary (codeC1Family.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    c1ETSList.toFinset).card = 0
  rw [hbd, Finset.card_empty]

private lemma c1_not_mem_rowSpace_via_latZ (l₀ : Fin 3) (t₀ : Fin 108)
    (l : List (Fin (2 * 6 * 216))) (hnodup : l.Nodup)
    (hsum : (l.map fun v ↦
      evalNatLatZ 216 108 c1BF c1BG c1AFInv c1AGInv l₀.val t₀.val v.val).sum = 1) :
    indicatorVec l.toFinset ∉ codeC1.HX.generatedBy := by
  refine not_mem_generatedBy_of_dotProduct codeC1.HX
    (w := latentPeriodicCoeff 2 108 rfl l₀ t₀ ᵥ* codeC1.HZLat) ?_ ?_
  · rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    exact latentPeriodicCoeff_ker 2 108 codeC1Family rfl true (by decide)
      (quotient_comm3_of_nat codeC1Family rfl c1AF c1BF c1AG c1BG c1_spec (by decide)) l₀ t₀
  · rw [dotProduct_list_toFinset hnodup]
    have hmap : l.map (latentPeriodicCoeff 2 108 rfl l₀ t₀ ᵥ* codeC1.HZLat) =
        l.map fun v ↦ evalNatLatZ 216 108 c1BF c1BG c1AFInv c1AGInv l₀.val t₀.val v.val :=
      List.map_congr_left fun v _ ↦ by
        rw [codeC1,
          latentPeriodicCoeff_vecMul_HZLat_apply 2 108 codeC1Family rfl l₀ t₀ v]
        exact evalLatZVal_quot_eq_nat codeC1Family rfl c1AF c1BF c1AG c1BG c1AFInv c1AGInv
          c1_spec (by decide) (by decide) l₀ t₀ v
    rw [hmap, hsum]

/-- The incidence vector of `c1ETSSupport` lies outside `\mathrm{Row}(H_X)`. -/
theorem c1ETS_not_mem_rowSpace_HX : indicatorVec c1ETSSupport ∉ codeC1.HX.generatedBy :=
  c1_not_mem_rowSpace_via_latZ 2 0 c1ETSList (by decide) (by decide)

/-- Cycle-`8` ETS upper bound `d_X \le 10` for `C_1`. -/
theorem codeC1_distX_le_ten : codeC1.distX ≤ 10 :=
  cycle8_css_upper_X codeC1 c1ETS_isCycle8ConnectedETS c1ETS_not_mem_rowSpace_HX

/-! ### Printed residual support and `Z`-side latent witness on `C_1` (Example 7.8) -/

private def c1Ex78List : List (Fin (2 * 6 * 216)) :=
  [c1Var 0 204, c1Var 1 26, c1Var 2 136, c1Var 3 60, c1Var 4 180,
   c1Var 5 100, c1Var 7 183, c1Var 8 78, c1Var 10 111, c1Var 11 168]

/-- The printed weight-`10` residual support for `C_1`. -/
def c1Ex78Support : Finset (Fin (2 * 6 * 216)) := c1Ex78List.toFinset

/-- Coordinate `4` of `H_X \mathbf{1}_{S_{7.8}}^{\mathsf T}` equals `1`, witnessing that
`\mathbf{1}_{S_{7.8}} \notin \mathrm{Ker}(H_X)`. -/
theorem c1Ex78_mulVec_HX_four :
    (codeC1.HX *ᵥ indicatorVec c1Ex78Support) ⟨4, by decide⟩ = 1 := by
  let r4 : Fin (3 * 216) := ⟨4, by decide⟩
  change dotProduct (codeC1.HX r4) (indicatorVec c1Ex78List.toFinset) = 1
  rw [dotProduct_comm, dotProduct_list_toFinset (by decide : c1Ex78List.Nodup)]
  have hmap : c1Ex78List.map (codeC1.HX r4) = c1Ex78List.map (fun v ↦
      let blk := v.val / 216
      let uf : Fin 6 := ⟨blk % 6, Nat.mod_lt _ (by decide)⟩
      let res := if blk / 6 = 0 then (c1AF uf * 4 + c1BF uf) % 216
        else (c1AG uf * 4 + c1BG uf) % 216
      if res = v.val % 216 then 1 else 0) := List.map_congr_left fun v _ ↦ by
    rw [codeC1, affineHX_apply codeC1Family 3 (by decide) r4 v]
    let uf : Fin 6 := ⟨v.val / 216 % 6, Nat.mod_lt _ (by decide)⟩
    have hu : (v.divNat.modNat.val : ZMod 6) - (r4.divNat.val : ZMod 6) =
        (uf.val : ZMod 6) := by
      have h0 : r4.divNat.val = 0 := by decide
      have hd : v.divNat.modNat.val = v.val / 216 % 6 := rfl
      rw [h0, hd]
      simp [uf]
    have hev (isF : Bool) : (evalAff codeC1Family isF
        ((v.divNat.modNat.val : ZMod 6) - (r4.divNat.val : ZMod 6)) r4.modNat = v.modNat) ↔
        ((if isF then (c1AF uf * 4 + c1BF uf) % 216
          else (c1AG uf * 4 + c1BG uf) % 216) = v.val % 216) := by
      have hq := evalAff_quot_val codeC1Family (m := 1) (Q := 216) (one_mul 216).symm
        c1AF c1BF c1AG c1BG c1_spec isF (uf.val : ZMod 6) r4.modNat
      rw [c1_quot1_eq] at hq
      rw [Fin.ext_iff, hu, hq,
        show (⟨(uf.val : ZMod 6).val, ZMod.val_lt _⟩ : Fin 6) = uf from
          Fin.ext (ZMod.val_cast_of_lt uf.isLt),
        show r4.modNat.val = 4 by decide]
      rfl
    dsimp only
    rw [if_congr (hev _) rfl rfl]
    by_cases hb : v.val / 216 / 6 = 0 <;>
      simp [show (decide (v.divNat.divNat = 0)) = (decide (v.val / 216 / 6 = 0)) by
        simp [Fin.ext_iff], hb, uf]
  rw [hmap]
  decide

/-- The printed weight-`10` support for `C_1` has nonzero `H_X`-syndrome. -/
theorem c1Ex78_mulVec_HX_ne_zero : codeC1.HX *ᵥ indicatorVec c1Ex78Support ≠ 0 := fun h ↦ by
  have h4 := congrFun h ⟨4, by decide⟩
  rw [c1Ex78_mulVec_HX_four] at h4
  exact one_ne_zero h4

/-- The printed weight-`10` support for `C_1` does not belong to `C_X = \mathrm{Ker}(H_X)`. -/
theorem c1Ex78_not_mem_codeX : indicatorVec c1Ex78Support ∉ codeC1.codeX := by
  rw [codeC1.mem_codeX_iff]
  exact c1Ex78_mulVec_HX_ne_zero

/-- The printed weight-`10` support for `C_1` has zero `H_Z`-syndrome and lies outside
`\mathrm{Row}(H_X)`, certifying `d_X \le 10` as a pure-`X` decoder-failure residual. -/
theorem c1Ex78_repaired_pureX_residual :
    codeC1.HZ *ᵥ indicatorVec c1Ex78Support = 0 ∧
    indicatorVec c1Ex78Support ∉ codeC1.HX.generatedBy ∧ codeC1.distX ≤ 10 := by
  have hnodup : c1Ex78List.Nodup := by decide
  have hker : codeC1.HZ *ᵥ indicatorVec c1Ex78Support = 0 := by
    have hq := (hz_deg2_of_evalNatHZ codeC1Family (m := 1) (Q := 216) (one_mul 216).symm
      c1AF c1BF c1AG c1BG c1_spec c1Ex78List hnodup (by decide)).2.2
    rwa [c1_quot1_eq] at hq
  have hrow : indicatorVec c1Ex78Support ∉ codeC1.HX.generatedBy :=
    c1_not_mem_rowSpace_via_latZ 0 16 c1Ex78List hnodup (by decide)
  have hle := decoder_failure_upper_X codeC1 (indicatorVec c1Ex78Support, 0) (0, 0)
    (by simp [hker]) (by simp) (by simpa using hrow)
  have hwt : pauliWeight
      ((indicatorVec c1Ex78Support, (0 : Fin (2 * 6 * 216) → ZMod 2)) + (0, 0)) = 10 := by
    rw [Prod.mk_add_mk, add_zero, add_zero, pauliWeight_pureX rfl, hammingWeight_indicator,
      c1Ex78Support, List.toFinset_card_of_nodup hnodup]
    rfl
  rw [hwt] at hle
  exact ⟨hker, hrow, hle⟩

/-- Weight-`24` latent `Z`-type codeword on `C_1` obtained from `e_0 + e_{108}` in the first
latent `Z` row block. -/
def c1ZLatWitness : Fin (2 * 6 * 216) → ZMod 2 :=
  latentPeriodicCoeff 2 108 rfl 0 0 ᵥ* codeC1.HZLat

/-- Defining equation for `c1ZLatWitness`. -/
theorem c1ZLatWitness_def :
    c1ZLatWitness = latentPeriodicCoeff 2 108 rfl 0 0 ᵥ* codeC1.HZLat := by
  unfold c1ZLatWitness
  rfl

/-- Genuine `Z`-side witness on `C_1` certifying `d_Z^{(\mathrm{lat})} \le 24` and `d_Z \le 24`
via both the latent upper bound and the pure-`Z` decoder-failure criterion. -/
theorem codeC1_distZ_le_twenty_four : codeC1.distZLat ≤ 24 ∧ codeC1.distZ ≤ 24 := by
  have hker :
      (codeC1.HX * codeC1.HZLat.transpose) *ᵥ latentPeriodicCoeff 2 108 rfl 0 0 = 0 :=
    latentPeriodicCoeff_ker 2 108 codeC1Family rfl true (by decide)
      (quotient_comm3_of_nat codeC1Family rfl c1AF c1BF c1AG c1BG c1_spec (by decide)) 0 0
  have hind : c1ZLatWitness = indicatorVec (periodicBlockSupport 2 108 rfl
      (hzLatOffsets (codeC1Family.quotient 2 108 rfl) 0 0)) := by
    simpa [c1ZLatWitness, codeC1] using
      latentPeriodicCoeff_vecMul_lat_eq_indicator 2 108 codeC1Family rfl 0 0 true
  have hwt : hammingWeight c1ZLatWitness = 24 := by
    rw [hind, hammingWeight_indicator, card_periodicBlockSupport]
  let w8List : List (Fin (2 * 6 * 8)) := [mkCoord 8 0 0, mkCoord 8 1 0]
  have hw8_nodup : w8List.Nodup := by decide
  have hw_ker : codeC1.HZ *ᵥ
      multiBlockLift (2 * 6) (m := 27) (Q := 8) rfl (indicatorVec w8List.toFinset) = 0 := by
    change (codeC1Family.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ _ = 0
    rw [quotient_mulVec_HZ_eq_zero_iff codeC1Family 3 (by decide) 27 8 rfl
      (multiBlockLift_mem_multiBlockSubmodule (2 * 6) (m := 27) (Q := 8) rfl _),
      multiBlockCompress_multiBlockLift]
    exact (hz_deg2_of_evalNatHZ codeC1Family (m := 27) (Q := 8) rfl
      c1AF c1BF c1AG c1BG c1_spec w8List hw8_nodup (by decide)).2.2
  have hrow : c1ZLatWitness ∉ codeC1.HZ.generatedBy := by
    refine not_mem_generatedBy_of_dotProduct codeC1.HZ hw_ker ?_
    rw [dotProduct_comm, dotProduct_multiBlockLift_left, dotProduct_list_toFinset hw8_nodup]
    have hmap : (w8List.map fun idx ↦ ∑ q : Fin 27,
        c1ZLatWitness (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
          blockIndexEquiv (m := 27) (Q := 8) rfl ((finProdFinEquiv.symm idx).2, q)))) =
        w8List.map fun idx ↦ ∑ q : Fin 27,
          evalNatLatZ 216 108 c1BF c1BG c1AFInv c1AGInv 0 0
            (idx.divNat.val * 216 + (idx.modNat.val + 8 * q.val)) := by
      refine List.map_congr_left fun idx _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change c1ZLatWitness (finProdFinEquiv (idx.divNat,
        blockIndexEquiv (m := 27) (Q := 8) rfl (idx.modNat, q))) = _
      rw [c1ZLatWitness, codeC1,
        latentPeriodicCoeff_vecMul_HZLat_apply 2 108 codeC1Family rfl 0 0,
        evalLatZVal_quot_eq_nat codeC1Family rfl c1AF c1BF c1AG c1BG c1AFInv c1AGInv
          c1_spec (by decide) (by decide) 0 0,
        blockIndexEquiv_apply,
        show (finProdFinEquiv (idx.divNat, ⟨idx.modNat.val + 8 * q.val, by omega⟩) :
          Fin (2 * 6 * 216)).val =
          idx.divNat.val * 216 + (idx.modNat.val + 8 * q.val) by
          simp [finProdFinEquiv]; ring]
      rfl
    rw [hmap]
    decide
  have hlat : codeC1.distZLat ≤ 24 := by
    have h := (latent_upper_Z codeC1 hker hrow).1
    rwa [show latentPeriodicCoeff 2 108 rfl 0 0 ᵥ* codeC1.HZLat = c1ZLatWitness from rfl,
      hwt] at h
  have hkerX : codeC1.HX *ᵥ c1ZLatWitness = 0 := by
    rw [c1ZLatWitness, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    exact hker
  have hdec := decoder_failure_upper_Z codeC1 (0, c1ZLatWitness) (0, 0)
    (by simp [hkerX]) (by simp) (by simpa using hrow)
  have hpwt : pauliWeight
      (((0 : Fin (2 * 6 * 216) → ZMod 2), c1ZLatWitness) + (0, 0)) = 24 := by
    rw [Prod.mk_add_mk, add_zero, add_zero, pauliWeight_pureZ rfl, hwt]
  rw [hpwt] at hdec
  exact ⟨hlat, hdec⟩

/-! ### Exact ranks, logical dimension, and Tanner girth `8` for `C_1` (Example 7.7) -/

private def c1XCols : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 162, 163, 189, 190]

private def c1XInvRows : List ℕ :=
  [0x224d1001080283440412, 0x624d3423d327b19429a0, 0x1041208249248201041, 0x224c1001080603040412,
   0x66df3d03c127b5166184, 0x1001000008040000, 0x22441001082201040412, 0x66dd3d235127b5966984,
   0x1049209000041248208, 0x22041001090201040410, 0x66cd3c27d127b1962984, 0x41001000201040000,
   0x20041001000201040400, 0x664d3427436e950660a4, 0x1249209001001248209, 0x224d34914802034d2012,
   0x624d7423d127918429a0, 0x1041001008001040008, 0x224d34830802034d2412, 0x66dd3d03d126b5966184,
   0x41040000001000, 0x224d3403412691042080, 0x66cd3d23d12fb1966984, 0x1041009200001040208,
   0x224d30010802134c0412, 0x664d3c23d167b1962980, 0x2a49068b0c904b6c3653,
   0x7802632d1dbddfec57f3, 0x249249008208208241, 0x2a4902090c904b6c1653, 0x7810632d9db5dbec5ff3,
   0x1000008200000000200, 0x2a49260b45b4d92432c1, 0x788063299df5dbec1ff7, 0x1000040008209040008,
   0x2a48060b45b4c92c32c1, 0x7c00632d0dbcff7c56f3, 0x1000201049249241049, 0x2a41060b45b4496c32c1,
   0x7c922a0d1dbcdbfe1ed7, 0x1001000008201000008, 0x2a09060b45b04b6c32c1, 0x7800630d9dbddfec5ff3,
   0x1008001049209041049, 0x2849060b45904b6c32c3, 0x780062299db5dbec1ff3, 0x1040000008000000008,
   0x2800229b449049251641, 0x78006b2d0fbcff7c56d3, 0x1200001048209041048, 0x2a49061b4c904b6c3253,
   0x7800232d0dbcdf6c56f3, 0x49208049208009241, 0x84d160a4d924a6836c3, 0x1ecd5f0a4c926a7a7677,
   0x1041001008000040008, 0xa4d160a4c924a683653, 0x1e4d570ede9b4eea7f53, 0x249208048208209240,
   0x804329a449248211641, 0x1a4d170edc9b6ef87f53, 0x41001000001040000, 0x804328a049248213241,
   0x1edd5e2ecc9a6afa3677, 0x1000040008209040048, 0x8043208049248201241, 0x1ecd5e0e4c926e7a3677,
   0x41009200001040208, 0x804360a4db6da6036d3, 0x1e4d5f0a4cd26a7a3673, 0x1000001008209041008,
   0x804160a4db6ca2836d3, 0x1a4d570edc9b4ee87f73, 0x41208049248201241, 0x805160a4db6486836d3,
   0x1edf5e2ecc9b6a7a3777, 0x1001001008201000008, 0x80d160a4db24a6836d1, 0x1edd5e0e4c9a6a7a3e77]

private def c1ZCols : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
   73, 74, 75, 76, 77, 78, 79]

private def c1ZInvRows : List ℕ :=
  [0x1ca4560a426016210086, 0x3e01b5a183edca62d8fa, 0x677714a85972a194fb97,
   0x1fb2f07ae5f5c1c648ac, 0x66180b70bf8aee3568c2, 0x69116c3e51a33cc4f545,
   0x11d6ae6d02bde9b72e45, 0x500ed2f05da1325b12b0, 0x180a3ce1b3f99362781b,
   0x50a63bc573db01637593, 0x1b6173666869f6d38c83, 0x9dc9acca9447a95567e, 0x7deafb0a587f2ff3206a,
   0x281ce56159d2464c0269, 0x3ad266bd0a71fd770cd5, 0x4aa90764c82ad2c10d89, 0x5afe8e50e627ab8e772,
   0xc73faf9bf26006db13c, 0x547da8d9fa073276a1bc, 0x251305d160180b848050, 0x5ec041733b0abe317b41,
   0x3203dc6eb254fd22ade7, 0x21c0f6ede8863c995477, 0x43388db5500ed2842cb9,
   0x4a04ee51e658a1796aab, 0x47dbfd9d7708d2ac9cb5, 0x749698acec295d4e6678,
   0x6c9ca40d57d0ce6c1e43, 0x17acdc44b557f99a8d68, 0x477954974811efccbcda,
   0x3ff30d9b62180ae58370, 0x51d41ee317b45dcc71d, 0x256086c7ef843cb1447b, 0x73d1647c53a3bda5fe65,
   0x672af3485a7f2e92234a, 0x4a1bae7008cc125ed219, 0x5e62e878041381515b2e,
   0x3e9276bd0a71fc770cd3, 0x6a7c1d7879aaf8146946, 0x7ece034c6a69f26b3c0c,
   0x5da93215530358e3e7c2, 0x59d885f7520ed3e52b99, 0x3a1dd050e2f7c56ee823,
   0x32cc6a835bd2c52b4911, 0x507621d9c25b2b3611dd, 0x5d05db207d792bdb80e1,
   0x43c7bcfcb988688b8457, 0x60efd624f076ce40af4f, 0x4d3931c899c3715c42f, 0x354ee431a33586a2588d,
   0x29dedad3b82504c511b3, 0x5c8a7dcdb5fb13426411, 0x69334ce85932b4d4f931,
   0x43388db7500ed2842cb9, 0x366c2aa95dd1c503591f, 0x1fb2e07ae5f5c1c648ac,
   0x4fb4461506ae68e6356b, 0x1a72cf88240b8a4f7b76, 0x5c05db207d7d2b5b80e1,
   0x5475a8d9fa473276b1bc, 0x3e01b5a183edca62c8fa, 0x19b915e4731b53fdc79b, 0xe3b9f760bdc9256d60f,
   0x588a7dcdb5fb13426411, 0x1ae00842020001610320, 0x17acdc44b553f99a8d68,
   0x654036c1fe94b4f9483d, 0x749698acec295d0e6678, 0x6b8ea542981f389323cc,
   0x7c4b802e3216d861afc9, 0xd0b09d020d859809251, 0x81e0c3e50a3385c45c4, 0x6bdb599de05a2ec7867e,
   0x40cfb6ede9863809e4f6, 0x26984a5cb1886f1574c8, 0xb2a90b3f193f60206f, 0x52119291bb35813caa12,
   0x626a55462809e4483c8a, 0x17df6f523bcaceafc949]

/-- Exact binary rank `\mathrm{rank}(H_X) = 646` for `C_1`. -/
theorem codeC1_HX_rank : codeC1.HX.rank = 646 := by
  have hbase := hasConstBlockKer_of_baseInv codeC1Family (m := 8) (Q := 27) rfl
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide) false
    c1XCols c1XInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC1Family (Q₀ := 27) (s := 3) rfl
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide) false
    [2049, 2050] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC1Family c1AF c1AFInv c1BF c1AG c1AGInv c1BG
    c1_spec (by decide) (by decide) false hker

/-- Exact binary rank `\mathrm{rank}(H_Z) = 646` for `C_1`. -/
theorem codeC1_HZ_rank : codeC1.HZ.rank = 646 := by
  have hbase := hasConstBlockKer_of_baseInv codeC1Family (m := 8) (Q := 27) rfl
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide) true
    c1ZCols c1ZInvRows (by decide)
  have hker := hasConstBlockKer_of_tower codeC1Family (Q₀ := 27) (s := 3) rfl
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide) true
    [2049, 2112, 2176] [] hbase (by decide)
  exact rank_eq_of_hasConstBlockKer codeC1Family c1AF c1AFInv c1BF c1AG c1AGInv c1BG
    c1_spec (by decide) (by decide) true hker

/-- Exact CSS logical qubit dimension `\dim(C_X / C_Z^\perp) = 1300` for `C_1`. -/
theorem codeC1_logical_dim :
    Module.finrank (ZMod 2)
      (codeC1.codeX ⧸ codeC1.codeZ.euclideanDual.comap codeC1.codeX.subtype) = 1300 :=
  css_finrank_logical_quotient_eq codeC1 codeC1_orthog codeC1_HX_rank codeC1_HZ_rank

/-- Tanner graph extended girth and girth equal `8` for `codeC1.HX`. -/
theorem codeC1_HX_girth :
    (tannerGraph codeC1.HX).egirth = 8 ∧ (tannerGraph codeC1.HX).girth = 8 := by
  let w := mkAff6HXCycle8 codeC1Family c1AF c1BF c1AG c1BG c1_spec
    (c1Var 4 75) (c1Chk 0 0) (c1Var 0 87) (c1Chk 1 9)
    (c1Var 1 96) (c1Chk 0 75) (c1Var 5 153) (c1Chk 1 186) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC1Family
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide)
    false (by decide) w hw

/-- Tanner graph extended girth and girth equal `8` for `codeC1.HZ`. -/
theorem codeC1_HZ_girth :
    (tannerGraph codeC1.HZ).egirth = 8 ∧ (tannerGraph codeC1.HZ).girth = 8 := by
  let w := mkAff6HZCycle8 codeC1Family c1AF c1BF c1AG c1BG c1_spec
    (c1Var 1 196) (c1Chk 0 0) (c1Var 0 76) (c1Chk 1 136)
    (c1Var 1 44) (c1Chk 0 88) (c1Var 5 28) (c1Chk 1 192) (by decide)
  have hw : w.IsCycle ∧ w.length = 8 :=
    isCycle_mkCycle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  exact tannerGraph_egirth_girth_eq_eight_of_aff6 codeC1Family
    c1AF c1AFInv c1BF c1AG c1AGInv c1BG c1_spec (by decide) (by decide)
    true (by decide) w hw

end Papers.arxiv_2604_15307

end
