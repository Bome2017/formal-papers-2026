module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.LowerBoundsSetInter

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Algebraic Scanners, Bounded-Time BSS Framework, and Non-Vacuity (§7, §8)

This module completes the formalization of Sections 7 and 8 of `arXiv:2609.17082` under standard
Lean axioms, together with unconditional non-degenerate joint-hypothesis witnesses for the general
framework theorems:

* **Section 7: Applications to Algebraic Scanners (`main.tex:2161-2236`)**:
  * **Theorem 7.2 (`thm:scanner-to-communication`, `main.tex:2185-2193`)**:
    `scanner_to_communication_real`, `scanner_to_communication_field`, and
    `scanner_to_communication_complex`.
  * **Corollary 7.3 (`cor:scanner-lb`, `main.tex:2205-2212`)**:
    `scanner_lb_epsL2Dist`, `scanner_lb_bichromaticCollision_real`,
    `scanner_lb_bichromaticCollision_complex`, and `scanner_lb_epsL2_and_collision`.
  * **Corollary 7.4 (`cor:scanner-lb-gcd`, `main.tex:2226-2236`)**:
    `resultant_monicFromRoots_eq_evalXY_siPoly`, `not_isCoprime_monicFromRoots_iff`,
    `scanner_lb_gcd_complex`, `scanner_lb_resultant_complex`, and `scanner_lb_gcd_and_resultant`.
* **Section 8: Bounded-Time BSS Machines and BSS Communication Framework (`main.tex:2237-2592`)**:
  * **Traces and reduced branch-test numerator products (`main.tex:2470-2493`)**:
    `BSSTreePath`, `BSSOuterTrace`, `BSSDetProtocol.traceOf`, `BSSDetProtocol.RealizableTrace`, and
    `BSSDetProtocol.traceNumProd`.
  * **Claim 8.7 (`claim:subset-bss-case`, `main.tex:2495-2499`)**: `claim_subset_bss_case`.
  * **Claim 8.8 (`claim:transcript-origin`, `main.tex:2531-2540`)**: `claim_transcript_origin`.
  * **Theorem 8.6 (`thm:framework-R-BSS`, `main.tex:2451-2459`)**: `framework_real_bss`,
    `framework_real_bss_threshold`, and `framework_real_bss_strictThreshold`.
* **Joint non-vacuity witnesses (`docs/CHECKLIST.md`)**:
  explicit $n = 3$ witnesses on non-degenerate domain polynomials.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix Topology ENNReal
open Set Filter Polynomial MvPolynomial

/-! ### Section 7: Algebraic Scanners and Communication Simulation (`main.tex:2161-2236`) -/

private theorem memLen_le_maxMem_real :
    ∀ {rem memLen : ℕ} (T : RealScannerTree rem memLen), memLen ≤ T.maxMem
  | _, _, .done _ => le_rfl
  | _, _, .stepNoAppendNoQuery next => memLen_le_maxMem_real next
  | _, _, .stepAppendNoQuery _ next => Nat.le_of_succ_le (memLen_le_maxMem_real next)
  | _, _, .stepNoAppendQuery _ ltN _ _ =>
    (memLen_le_maxMem_real ltN).trans (le_max_left _ _)
  | _, _, .stepAppendQuery _ _ ltN _ _ =>
    (Nat.le_of_succ_le (memLen_le_maxMem_real ltN)).trans (le_max_left _ _)

private theorem memLen_le_maxMem_zeroTest {F : Type*} [CommSemiring F] :
    ∀ {rem memLen : ℕ} (T : ZeroTestScannerTree F rem memLen), memLen ≤ T.maxMem
  | _, _, .done _ => le_rfl
  | _, _, .stepNoAppendNoQuery next => memLen_le_maxMem_zeroTest next
  | _, _, .stepAppendNoQuery _ next => Nat.le_of_succ_le (memLen_le_maxMem_zeroTest next)
  | _, _, .stepNoAppendQuery _ zN _ =>
    (memLen_le_maxMem_zeroTest zN).trans (le_max_left _ _)
  | _, _, .stepAppendQuery _ _ zN _ =>
    (Nat.le_of_succ_le (memLen_le_maxMem_zeroTest zN)).trans (le_max_left _ _)

private noncomputable def univAtCoord {F : Type*} [CommSemiring F] {n : ℕ}
    (f : Polynomial F) (coord : Fin n) : MvPolynomial (Fin n) F :=
  Polynomial.aeval (MvPolynomial.X coord) f

private theorem eval_univAtCoord {F : Type*} [CommSemiring F] {n : ℕ}
    (f : Polynomial F) (coord : Fin n) (w : Fin n → F) :
    MvPolynomial.eval w (univAtCoord f coord) = f.eval (w coord) := by
  dsimp [univAtCoord]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private def scannerStepPartyCoord (n r : ℕ) (hr : r + 1 ≤ 2 * n) : Party × Fin n :=
  if h : 2 * n - (r + 1) < n then
    (.alice, ⟨2 * n - (r + 1), h⟩)
  else
    (.bob, ⟨2 * n - (r + 1) - n, by omega⟩)

private theorem scannerStepPartyCoord_eval {F : Type*} [CommSemiring F] {n r : ℕ}
    (hr : r + 1 ≤ 2 * n) (f : Polynomial F) (u : (Fin n → F) × (Fin n → F)) :
    (let pc := scannerStepPartyCoord n r hr
     match pc.1 with
     | .alice => MvPolynomial.eval u.1 (univAtCoord f pc.2)
     | .bob => MvPolynomial.eval u.2 (univAtCoord f pc.2)) =
      f.eval (concatVec u.1 u.2 ⟨2 * n - (r + 1), by omega⟩) := by
  dsimp [scannerStepPartyCoord]
  split_ifs with h
  · dsimp only
    rw [eval_univAtCoord]
    have hidx : (⟨2 * n - (r + 1), by omega⟩ : Fin (2 * n)) =
        Fin.cast (two_mul n).symm (Fin.castAdd n ⟨2 * n - (r + 1), h⟩) := by
      ext; simp
    rw [hidx]
    change f.eval (u.1 ⟨2 * n - (r + 1), h⟩) =
      f.eval (concatVec u.1 u.2 (Fin.cast (two_mul n).symm (Fin.castAdd n ⟨2 * n - (r + 1), h⟩)))
    rw [concatVec_castAdd]
  · dsimp only
    rw [eval_univAtCoord]
    have hidx : (⟨2 * n - (r + 1), by omega⟩ : Fin (2 * n)) =
        Fin.cast (two_mul n).symm (Fin.natAdd n ⟨2 * n - (r + 1) - n, by omega⟩) := by
      ext; simp; omega
    rw [hidx]
    change f.eval (u.2 ⟨2 * n - (r + 1) - n, by omega⟩) =
      f.eval (concatVec u.1 u.2
        (Fin.cast (two_mul n).symm (Fin.natAdd n ⟨2 * n - (r + 1) - n, by omega⟩)))
    rw [concatVec_natAdd]

private noncomputable def realScannerToProtocol {n : ℕ} :
    ∀ {rem memLen trLen : ℕ}, rem ≤ 2 * n → (Fin memLen → Fin trLen) →
      RealScannerTree rem memLen → RealProtocolTree n trLen
  | 0, _, _, _, _, .done acc => .leaf acc
  | _ + 1, _, _, hr, memMap, .stepNoAppendNoQuery next =>
    realScannerToProtocol (Nat.le_of_succ_le hr) memMap next
  | r + 1, _, trLen, hr, memMap, .stepAppendNoQuery f next =>
    let pc := scannerStepPartyCoord n r hr
    let memMap' := Fin.snoc (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let sub := realScannerToProtocol (Nat.le_of_succ_le hr) memMap' next
    .node pc.1 (univAtCoord f pc.2) 0 sub sub sub
  | _ + 1, _, _, hr, memMap, .stepNoAppendQuery Q ltN eqN gtN =>
    let memMap' := Fin.castSucc ∘ memMap
    let hr' := Nat.le_of_succ_le hr
    .node .alice 0 (MvPolynomial.rename memMap' Q)
      (realScannerToProtocol hr' memMap' ltN)
      (realScannerToProtocol hr' memMap' eqN)
      (realScannerToProtocol hr' memMap' gtN)
  | r + 1, _, trLen, hr, memMap, .stepAppendQuery f Q ltN eqN gtN =>
    let pc := scannerStepPartyCoord n r hr
    let memMap' := Fin.snoc (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let hr' := Nat.le_of_succ_le hr
    .node pc.1 (univAtCoord f pc.2) (MvPolynomial.rename memMap' Q)
      (realScannerToProtocol hr' memMap' ltN)
      (realScannerToProtocol hr' memMap' eqN)
      (realScannerToProtocol hr' memMap' gtN)

private theorem realScannerToProtocol_spec {n : ℕ} :
    ∀ {rem memLen trLen : ℕ} (hr : rem ≤ 2 * n) (memMap : Fin memLen → Fin trLen)
      (T : RealScannerTree rem memLen),
      (realScannerToProtocol (n := n) hr memMap T).cost ≤ (T.maxMem - memLen) + T.maxQueries ∧
      ∀ (tr : Fin trLen → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)),
        (realScannerToProtocol (n := n) hr memMap T).evalFrom tr u =
          T.evalFrom (tr ∘ memMap)
            (fun k : Fin rem ↦ concatVec u.1 u.2 ⟨2 * n - rem + k.1, by omega⟩)
  | 0, _, _, _, _, .done acc =>
    ⟨by simp [realScannerToProtocol], fun _ _ ↦ rfl⟩
  | r + 1, _, _, hr, memMap, .stepNoAppendNoQuery next => by
    obtain ⟨hcost, hev⟩ := realScannerToProtocol_spec (n := n) (Nat.le_of_succ_le hr) memMap next
    refine ⟨by simpa [realScannerToProtocol] using hcost, fun tr u ↦ ?_⟩
    simp only [realScannerToProtocol, RealScannerTree.evalFrom_stepNoAppendNoQuery, hev]
    congr 1; ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
  | r + 1, memLen, trLen, hr, memMap, .stepAppendNoQuery f next => by
    let memMap' : Fin (memLen + 1) → Fin (trLen + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap) (Fin.last trLen)
    obtain ⟨hcost, hev⟩ := realScannerToProtocol_spec (n := n) (Nat.le_of_succ_le hr) memMap' next
    have hmem_le : memLen + 1 ≤ next.maxMem := memLen_le_maxMem_real next
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [realScannerToProtocol, RealProtocolTree.cost_node, max_self,
        RealScannerTree.maxMem_stepAppendNoQuery, RealScannerTree.maxQueries_stepAppendNoQuery]
      dsimp only [memMap'] at hcost
      have := hcost; have := hmem_le; omega
    · simp only [realScannerToProtocol, RealProtocolTree.evalFrom_node, map_zero,
        lt_self_iff_false, ↓reduceIte, RealScannerTree.evalFrom_stepAppendNoQuery]
      have hmsg := scannerStepPartyCoord_eval hr f u
      dsimp only [memMap'] at hev
      rw [hev]
      congr 1
      · ext idx
        rcases Fin.eq_castSucc_or_eq_last idx with ⟨i₀, rfl⟩ | rfl
        · simp
        · simp only [Function.comp_apply, Fin.snoc_last]
          exact hmsg
      · ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
  | r + 1, _, _, hr, memMap, .stepNoAppendQuery Q ltN eqN gtN => by
    let memMap' := Fin.castSucc ∘ memMap
    let hr' := Nat.le_of_succ_le hr
    obtain ⟨hclt, hevlt⟩ := realScannerToProtocol_spec (n := n) hr' memMap' ltN
    obtain ⟨hceq, heveq⟩ := realScannerToProtocol_spec (n := n) hr' memMap' eqN
    obtain ⟨hcgt, hevgt⟩ := realScannerToProtocol_spec (n := n) hr' memMap' gtN
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [realScannerToProtocol, RealProtocolTree.cost_node,
        RealScannerTree.maxMem_stepNoAppendQuery, RealScannerTree.maxQueries_stepNoAppendQuery]
      dsimp only [memMap', hr'] at hclt hceq hcgt
      have := hclt; have := hceq; have := hcgt; omega
    · simp only [realScannerToProtocol, RealProtocolTree.evalFrom_node, MvPolynomial.eval_rename,
        RealScannerTree.evalFrom_stepNoAppendQuery]
      have hmem_eq (c : ℝ) : Fin.snoc tr c ∘ (Fin.castSucc ∘ memMap) = tr ∘ memMap := by
        ext i; simp
      have htail :
          ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
            Fin.succ) =
          fun k : Fin r ↦ concatVec u.1 u.2 ⟨2 * n - r + k.1, by omega⟩ := by
        ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
      dsimp only [memMap', hr'] at hevlt heveq hevgt
      rw [hmem_eq, hevlt, heveq, hevgt, hmem_eq, htail]
  | r + 1, memLen, trLen, hr, memMap, .stepAppendQuery f Q ltN eqN gtN => by
    let memMap' : Fin (memLen + 1) → Fin (trLen + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let hr' := Nat.le_of_succ_le hr
    obtain ⟨hclt, hevlt⟩ := realScannerToProtocol_spec (n := n) hr' memMap' ltN
    obtain ⟨hceq, heveq⟩ := realScannerToProtocol_spec (n := n) hr' memMap' eqN
    obtain ⟨hcgt, hevgt⟩ := realScannerToProtocol_spec (n := n) hr' memMap' gtN
    have hm_lt : memLen + 1 ≤ ltN.maxMem := memLen_le_maxMem_real ltN
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [realScannerToProtocol, RealProtocolTree.cost_node,
        RealScannerTree.maxMem_stepAppendQuery, RealScannerTree.maxQueries_stepAppendQuery]
      dsimp only [memMap', hr'] at hclt hceq hcgt
      have := hclt; have := hceq; have := hcgt; have := hm_lt; omega
    · simp only [realScannerToProtocol, RealProtocolTree.evalFrom_node, MvPolynomial.eval_rename,
        RealScannerTree.evalFrom_stepAppendQuery, Fin.val_zero, add_zero]
      have hmsg := scannerStepPartyCoord_eval hr f u
      have hmem_eq (v : ℝ) :
          Fin.snoc tr v ∘ Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap)
            (Fin.last trLen) = Fin.snoc (tr ∘ memMap) v := by
        ext idx
        rcases Fin.eq_castSucc_or_eq_last idx with ⟨i₀, rfl⟩ | rfl <;> simp
      have htail :
          ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
            Fin.succ) =
          fun k : Fin r ↦ concatVec u.1 u.2 ⟨2 * n - r + k.1, by omega⟩ := by
        ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
      dsimp only [memMap', hr'] at hevlt heveq hevgt
      rw [hevlt, heveq, hevgt, hmem_eq, htail]
      generalize scannerStepPartyCoord n r hr = pc0 at hmsg ⊢
      rcases pc0 with ⟨sp, coord⟩
      cases sp <;> dsimp only at hmsg ⊢ <;> rw [hmsg]

private noncomputable def zeroTestScannerToProtocol {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {rem memLen trLen : ℕ}, rem ≤ 2 * n → (Fin memLen → Fin trLen) →
      ZeroTestScannerTree F rem memLen → ZeroTestProtocolTree F n trLen
  | 0, _, _, _, _, .done acc => .leaf acc
  | _ + 1, _, _, hr, memMap, .stepNoAppendNoQuery next =>
    zeroTestScannerToProtocol (Nat.le_of_succ_le hr) memMap next
  | r + 1, _, trLen, hr, memMap, .stepAppendNoQuery f next =>
    let pc := scannerStepPartyCoord n r hr
    let memMap' := Fin.snoc (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let sub := zeroTestScannerToProtocol (Nat.le_of_succ_le hr) memMap' next
    .node pc.1 (univAtCoord f pc.2) 0 sub sub
  | _ + 1, _, _, hr, memMap, .stepNoAppendQuery Q zN nzN =>
    let memMap' := Fin.castSucc ∘ memMap
    let hr' := Nat.le_of_succ_le hr
    .node .alice 0 (MvPolynomial.rename memMap' Q)
      (zeroTestScannerToProtocol hr' memMap' zN)
      (zeroTestScannerToProtocol hr' memMap' nzN)
  | r + 1, _, trLen, hr, memMap, .stepAppendQuery f Q zN nzN =>
    let pc := scannerStepPartyCoord n r hr
    let memMap' := Fin.snoc (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let hr' := Nat.le_of_succ_le hr
    .node pc.1 (univAtCoord f pc.2) (MvPolynomial.rename memMap' Q)
      (zeroTestScannerToProtocol hr' memMap' zN)
      (zeroTestScannerToProtocol hr' memMap' nzN)

private theorem zeroTestScannerToProtocol_spec {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {rem memLen trLen : ℕ} (hr : rem ≤ 2 * n) (memMap : Fin memLen → Fin trLen)
      (T : ZeroTestScannerTree F rem memLen),
      (zeroTestScannerToProtocol (n := n) hr memMap T).cost ≤ (T.maxMem - memLen) + T.maxQueries ∧
      ∀ (tr : Fin trLen → F) (u : (Fin n → F) × (Fin n → F)),
        (zeroTestScannerToProtocol (n := n) hr memMap T).evalFrom tr u =
          T.evalFrom (tr ∘ memMap)
            (fun k : Fin rem ↦ concatVec u.1 u.2 ⟨2 * n - rem + k.1, by omega⟩)
  | 0, _, _, _, _, .done acc =>
    ⟨by simp [zeroTestScannerToProtocol], fun _ _ ↦ rfl⟩
  | r + 1, _, _, hr, memMap, .stepNoAppendNoQuery next => by
    obtain ⟨hcost, hev⟩ :=
      zeroTestScannerToProtocol_spec (n := n) (Nat.le_of_succ_le hr) memMap next
    refine ⟨by simpa [zeroTestScannerToProtocol] using hcost, fun tr u ↦ ?_⟩
    simp only [zeroTestScannerToProtocol, ZeroTestScannerTree.evalFrom_stepNoAppendNoQuery, hev]
    congr 1; ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
  | r + 1, memLen, trLen, hr, memMap, .stepAppendNoQuery f next => by
    let memMap' : Fin (memLen + 1) → Fin (trLen + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap) (Fin.last trLen)
    obtain ⟨hcost, hev⟩ :=
      zeroTestScannerToProtocol_spec (n := n) (Nat.le_of_succ_le hr) memMap' next
    have hmem_le : memLen + 1 ≤ next.maxMem := memLen_le_maxMem_zeroTest next
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.cost_node, max_self,
        ZeroTestScannerTree.maxMem_stepAppendNoQuery,
        ZeroTestScannerTree.maxQueries_stepAppendNoQuery]
      dsimp only [memMap'] at hcost
      have := hcost; have := hmem_le; omega
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.evalFrom_node, map_zero,
        ↓reduceIte, ZeroTestScannerTree.evalFrom_stepAppendNoQuery]
      have hmsg := scannerStepPartyCoord_eval hr f u
      dsimp only [memMap'] at hev
      rw [hev]
      congr 1
      · ext idx
        rcases Fin.eq_castSucc_or_eq_last idx with ⟨i₀, rfl⟩ | rfl
        · simp
        · simp only [Function.comp_apply, Fin.snoc_last]
          exact hmsg
      · ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
  | r + 1, _, _, hr, memMap, .stepNoAppendQuery Q zN nzN => by
    let memMap' := Fin.castSucc ∘ memMap
    let hr' := Nat.le_of_succ_le hr
    obtain ⟨hcz, hevz⟩ := zeroTestScannerToProtocol_spec (n := n) hr' memMap' zN
    obtain ⟨hcnz, hevnz⟩ := zeroTestScannerToProtocol_spec (n := n) hr' memMap' nzN
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.cost_node,
        ZeroTestScannerTree.maxMem_stepNoAppendQuery,
        ZeroTestScannerTree.maxQueries_stepNoAppendQuery]
      dsimp only [memMap', hr'] at hcz hcnz
      have := hcz; have := hcnz; omega
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.evalFrom_node,
        ZeroTestScannerTree.evalFrom_stepNoAppendQuery]
      have hmem_eq (c : F) : Fin.snoc tr c ∘ (Fin.castSucc ∘ memMap) = tr ∘ memMap := by
        ext i; simp
      have hQ_eq : MvPolynomial.eval (Fin.snoc tr (MvPolynomial.eval u.1 0))
          (MvPolynomial.rename (Fin.castSucc ∘ memMap) Q) = MvPolynomial.eval (tr ∘ memMap) Q := by
        rw [MvPolynomial.eval_rename, hmem_eq]
      have htail :
          ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
            Fin.succ) =
          fun k : Fin r ↦ concatVec u.1 u.2 ⟨2 * n - r + k.1, by omega⟩ := by
        ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
      dsimp only [memMap', hr'] at hevz hevnz
      by_cases hQ : MvPolynomial.eval (tr ∘ memMap) Q = 0
      · have hQ' : MvPolynomial.eval (Fin.snoc tr (MvPolynomial.eval u.1 0))
            (MvPolynomial.rename (Fin.castSucc ∘ memMap) Q) = 0 := hQ_eq.trans hQ
        simp only [hQ, hQ', ↓reduceIte, hevz, hmem_eq, htail]
      · have hQ' : MvPolynomial.eval (Fin.snoc tr (MvPolynomial.eval u.1 0))
            (MvPolynomial.rename (Fin.castSucc ∘ memMap) Q) ≠ 0 := by rwa [hQ_eq]
        simp only [hQ, hQ', ↓reduceIte, hevnz, hmem_eq, htail]
  | r + 1, memLen, trLen, hr, memMap, .stepAppendQuery f Q zN nzN => by
    let memMap' : Fin (memLen + 1) → Fin (trLen + 1) :=
      Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap) (Fin.last trLen)
    let hr' := Nat.le_of_succ_le hr
    obtain ⟨hcz, hevz⟩ := zeroTestScannerToProtocol_spec (n := n) hr' memMap' zN
    obtain ⟨hcnz, hevnz⟩ := zeroTestScannerToProtocol_spec (n := n) hr' memMap' nzN
    have hm_z : memLen + 1 ≤ zN.maxMem := memLen_le_maxMem_zeroTest zN
    refine ⟨?_, fun tr u ↦ ?_⟩
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.cost_node,
        ZeroTestScannerTree.maxMem_stepAppendQuery,
        ZeroTestScannerTree.maxQueries_stepAppendQuery]
      dsimp only [memMap', hr'] at hcz hcnz
      have := hcz; have := hcnz; have := hm_z; omega
    · simp only [zeroTestScannerToProtocol, ZeroTestProtocolTree.evalFrom_node,
        ZeroTestScannerTree.evalFrom_stepAppendQuery, Fin.val_zero, add_zero]
      have hmsg := scannerStepPartyCoord_eval hr f u
      have hmem_eq (v : F) :
          Fin.snoc tr v ∘ Fin.snoc (α := fun _ ↦ Fin (trLen + 1)) (Fin.castSucc ∘ memMap)
            (Fin.last trLen) = Fin.snoc (tr ∘ memMap) v := by
        ext idx
        rcases Fin.eq_castSucc_or_eq_last idx with ⟨i₀, rfl⟩ | rfl <;> simp
      have htail :
          ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
            Fin.succ) =
          fun k : Fin r ↦ concatVec u.1 u.2 ⟨2 * n - r + k.1, by omega⟩ := by
        ext k; simp only [Function.comp_apply, Fin.val_succ]; congr 1; ext; simp; omega
      dsimp only [memMap', hr'] at hevz hevnz
      classical
      have hgoal_v (v : F) (hv : v = f.eval (concatVec u.1 u.2 ⟨2 * n - (r + 1), by omega⟩)) :
          (if MvPolynomial.eval (Fin.snoc tr v)
              (MvPolynomial.rename (Fin.snoc (α := fun _ ↦ Fin (trLen + 1))
                (Fin.castSucc ∘ memMap) (Fin.last trLen)) Q) = 0 then
            (zeroTestScannerToProtocol hr' (Fin.snoc (α := fun _ ↦ Fin (trLen + 1))
              (Fin.castSucc ∘ memMap) (Fin.last trLen)) zN).evalFrom (Fin.snoc tr v) u
          else
            (zeroTestScannerToProtocol hr' (Fin.snoc (α := fun _ ↦ Fin (trLen + 1))
              (Fin.castSucc ∘ memMap) (Fin.last trLen)) nzN).evalFrom (Fin.snoc tr v) u) =
          (if MvPolynomial.eval (Fin.snoc (tr ∘ memMap)
              (f.eval (concatVec u.1 u.2 ⟨2 * n - (r + 1), by omega⟩))) Q = 0 then
            zN.evalFrom (Fin.snoc (tr ∘ memMap)
              (f.eval (concatVec u.1 u.2 ⟨2 * n - (r + 1), by omega⟩)))
              ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
                Fin.succ)
          else
            nzN.evalFrom (Fin.snoc (tr ∘ memMap)
              (f.eval (concatVec u.1 u.2 ⟨2 * n - (r + 1), by omega⟩)))
              ((fun k : Fin (r + 1) ↦ concatVec u.1 u.2 ⟨2 * n - (r + 1) + k.1, by omega⟩) ∘
                Fin.succ)) := by
        rw [← hv]
        have hQ_eq : MvPolynomial.eval (Fin.snoc tr v)
            (MvPolynomial.rename (Fin.snoc (α := fun _ ↦ Fin (trLen + 1))
              (Fin.castSucc ∘ memMap) (Fin.last trLen)) Q) =
            MvPolynomial.eval (Fin.snoc (tr ∘ memMap) v) Q := by
          rw [MvPolynomial.eval_rename, hmem_eq]
        rw [hQ_eq]
        by_cases hQ : MvPolynomial.eval (Fin.snoc (tr ∘ memMap) v) Q = 0
        · simp only [eq_true hQ, ↓reduceIte]; rw [hevz, hmem_eq, htail]
        · simp only [eq_false hQ, ↓reduceIte]; rw [hevnz, hmem_eq, htail]
      generalize scannerStepPartyCoord n r hr = pc0 at hmsg ⊢
      rcases pc0 with ⟨sp, coord⟩
      cases sp <;> dsimp only at hmsg ⊢ <;> exact hgoal_v _ hmsg

/-- **Theorem 7.2 over $\mathbb{R}$ (`thm:scanner-to-communication`, `main.tex:2185-2193`)**: if
$\mathrm{PCC}_{\mathbb{R}}(S) \ge r$ and `P` is an $(\ell, t)$-probabilistic algebraic scanner over
$\mathbb{R}$ recognizing $\widetilde{S} =
  \{X \circ Y \mid (X, Y) \in S\}$, then $\ell + t \ge r$. -/
theorem scanner_to_communication_real {n ℓ t : ℕ} {r : ℕ∞}
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hr : r ≤ pccReal S)
    {P : RealProbScanner (2 * n)}
    (hP : IsLTRealProbScanner P ℓ t (xyEquivFin2n ℝ n '' S)) :
    r ≤ (ℓ + t : ℕ∞) := by
  let P_comm : RealProbProtocol n :=
    { numProtocols := P.numScanners
      protocols := fun i ↦ realScannerToProtocol (n := n) le_rfl Fin.elim0 (P.scanners i)
      weights := P.weights
      weights_pos := P.weights_pos
      sum_weights := P.sum_weights }
  have hrec : P_comm.recognizesBoundedError S := by
    intro u
    have hmem_iff : xyEquivFin2n ℝ n u ∈ xyEquivFin2n ℝ n '' S ↔ u ∈ S :=
      (xyEquivFin2n ℝ n).injective.mem_set_image
    refine (hP.2 (xyEquivFin2n ℝ n u)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hev := (realScannerToProtocol_spec (n := n) le_rfl Fin.elim0 (P.scanners i)).2
      Fin.elim0 u
    have hvec : (fun k : Fin (2 * n) ↦ concatVec u.1 u.2 ⟨2 * n - 2 * n + k.1, by omega⟩) =
        xyEquivFin2n ℝ n u := by
      ext k; simp
    have heval_eq : (P_comm.protocols i).eval u = (P.scanners i).eval (xyEquivFin2n ℝ n u) := by
      rw [(P_comm.protocols i).eval_eq_evalFrom_of_eq Fin.elim0 u,
        (P.scanners i).eval_eq_evalFrom_of_eq ((Fin.elim0 : Fin 0 → ℝ) ∘ Fin.elim0)]
      dsimp only [P_comm]
      rw [hev, hvec]
    by_cases h1 : (P.scanners i).eval (xyEquivFin2n ℝ n u) = true ↔
        xyEquivFin2n ℝ n u ∈ xyEquivFin2n ℝ n '' S
    · have h2 : (P_comm.protocols i).eval u = true ↔ u ∈ S := by rwa [heval_eq, ← hmem_iff]
      simp only [h1, h2, ↓reduceIte]; rfl
    · have h2 : ¬ ((P_comm.protocols i).eval u = true ↔ u ∈ S) := by rwa [heval_eq, ← hmem_iff]
      simp only [h1, h2, ↓reduceIte]
  have hcost_le : P_comm.cost ≤ ℓ + t := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hc := (realScannerToProtocol_spec (n := n) (trLen := 0) le_rfl Fin.elim0 (P.scanners i)).1
    obtain ⟨hm, hq⟩ := hP.1 i
    dsimp only [P_comm]
    omega
  have hpcc_le : pccReal S ≤ (P_comm.cost : ℕ∞) := iInf₂_le P_comm hrec
  exact (hr.trans hpcc_le).trans (by exact_mod_cast hcost_le)

/-- **Theorem 7.2 over arbitrary commutative semirings (`thm:scanner-to-communication`,
`main.tex:2185-2193`)**. -/
theorem scanner_to_communication_field {F : Type*} [CommSemiring F] {n ℓ t : ℕ} {r : ℕ∞}
    {S : Set ((Fin n → F) × (Fin n → F))} (hr : r ≤ pccField S)
    {P : ZeroTestProbScanner F (2 * n)}
    (hP : IsLTZeroTestProbScanner P ℓ t (xyEquivFin2n F n '' S)) :
    r ≤ (ℓ + t : ℕ∞) := by
  let P_comm : ZeroTestProbProtocol F n :=
    { numProtocols := P.numScanners
      protocols := fun i ↦ zeroTestScannerToProtocol (n := n) le_rfl Fin.elim0 (P.scanners i)
      weights := P.weights
      weights_pos := P.weights_pos
      sum_weights := P.sum_weights }
  have hrec : P_comm.recognizesBoundedError S := by
    intro u
    have hmem_iff : xyEquivFin2n F n u ∈ xyEquivFin2n F n '' S ↔ u ∈ S :=
      (xyEquivFin2n F n).injective.mem_set_image
    refine (hP.2 (xyEquivFin2n F n u)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hev := (zeroTestScannerToProtocol_spec (n := n) le_rfl Fin.elim0 (P.scanners i)).2
      Fin.elim0 u
    have hvec : (fun k : Fin (2 * n) ↦ concatVec u.1 u.2 ⟨2 * n - 2 * n + k.1, by omega⟩) =
        xyEquivFin2n F n u := by
      ext k; simp
    have heval_eq : (P_comm.protocols i).eval u = (P.scanners i).eval (xyEquivFin2n F n u) := by
      rw [(P_comm.protocols i).eval_eq_evalFrom_of_eq Fin.elim0 u,
        (P.scanners i).eval_eq_evalFrom_of_eq ((Fin.elim0 : Fin 0 → F) ∘ Fin.elim0)]
      dsimp only [P_comm]
      rw [hev, hvec]
    by_cases h1 : (P.scanners i).eval (xyEquivFin2n F n u) = true ↔
        xyEquivFin2n F n u ∈ xyEquivFin2n F n '' S
    · have h2 : (P_comm.protocols i).eval u = true ↔ u ∈ S := by rwa [heval_eq, ← hmem_iff]
      simp only [h1, h2, ↓reduceIte]; rfl
    · have h2 : ¬ ((P_comm.protocols i).eval u = true ↔ u ∈ S) := by rwa [heval_eq, ← hmem_iff]
      simp only [h1, h2, ↓reduceIte]
  have hcost_le : P_comm.cost ≤ ℓ + t := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hc :=
      (zeroTestScannerToProtocol_spec (n := n) (trLen := 0) le_rfl Fin.elim0 (P.scanners i)).1
    obtain ⟨hm, hq⟩ := hP.1 i
    dsimp only [P_comm]
    omega
  have hpcc_le : pccField S ≤ (P_comm.cost : ℕ∞) := iInf₂_le P_comm hrec
  exact (hr.trans hpcc_le).trans (by exact_mod_cast hcost_le)

/-- **Theorem 7.2 over $\mathbb{C}$ (`thm:scanner-to-communication`, `main.tex:2185-2193`)**. -/
theorem scanner_to_communication_complex {n ℓ t : ℕ} {r : ℕ∞}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hr : r ≤ pccComplex S)
    {P : ComplexProbScanner (2 * n)}
    (hP : IsLTZeroTestProbScanner P ℓ t (xyEquivFin2n ℂ n '' S)) :
    r ≤ (ℓ + t : ℕ∞) :=
  scanner_to_communication_field hr hP

/-! #### Direct Coordinate-Inspection Memory Lower Bound for Scanners -/

private theorem realScannerTree_exists_inspected :
    ∀ {rem memLen : ℕ} (T : RealScannerTree rem memLen) (mem : Fin memLen → ℝ)
      (α : Fin rem → ℝ),
      ∃ I : Finset (Fin rem), I.card ≤ T.maxMem - memLen ∧
        ∀ β : Fin rem → ℝ, (∀ k ∈ I, β k = α k) → T.evalFrom mem β = T.evalFrom mem α
  | 0, _, .done _, _, _ => ⟨∅, by simp, fun _ _ ↦ rfl⟩
  | _ + 1, _, .stepNoAppendNoQuery next, mem, α => by
    obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected next mem (α ∘ Fin.succ)
    refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, by simpa using hcard, fun β hβ ↦ ?_⟩
    rw [RealScannerTree.evalFrom_stepNoAppendNoQuery, RealScannerTree.evalFrom_stepNoAppendNoQuery]
    exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
  | _ + 1, memLen, .stepAppendNoQuery f next, mem, α => by
    obtain ⟨I, hcard, heq⟩ :=
      realScannerTree_exists_inspected next (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ)
    have hmem_le : memLen + 1 ≤ next.maxMem := memLen_le_maxMem_real next
    refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
    · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
          ≤ (I.map ⟨Fin.succ, Fin.succ_injective _⟩).card + 1 := Finset.card_insert_le _ _
        _ = I.card + 1 := by rw [Finset.card_map]
        _ ≤ (next.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
        _ = next.maxMem - memLen := by have := hmem_le; omega
    · rw [RealScannerTree.evalFrom_stepAppendNoQuery, RealScannerTree.evalFrom_stepAppendNoQuery,
        hβ 0 (Finset.mem_insert_self _ _)]
      exact heq (β ∘ Fin.succ) fun k hk ↦
        hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))
  | _ + 1, _, .stepNoAppendQuery Q ltN eqN gtN, mem, α => by
    let qval := MvPolynomial.eval mem Q
    by_cases hlt : qval < 0
    · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected ltN mem (α ∘ Fin.succ)
      refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_, fun β hβ ↦ ?_⟩
      · simp only [Finset.card_map, RealScannerTree.maxMem_stepNoAppendQuery]; have := hcard; omega
      · simp only [RealScannerTree.evalFrom_stepNoAppendQuery, qval, hlt, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
    · by_cases heq0 : qval = 0
      · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected eqN mem (α ∘ Fin.succ)
        refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_, fun β hβ ↦ ?_⟩
        · simp only [Finset.card_map, RealScannerTree.maxMem_stepNoAppendQuery]
          have := hcard; omega
        · simp only [RealScannerTree.evalFrom_stepNoAppendQuery, qval, hlt, ↓reduceIte]
          dsimp only [qval] at heq0
          simp only [heq0, ↓reduceIte]
          exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
      · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected gtN mem (α ∘ Fin.succ)
        refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_, fun β hβ ↦ ?_⟩
        · simp only [Finset.card_map, RealScannerTree.maxMem_stepNoAppendQuery]
          have := hcard; omega
        · simp only [RealScannerTree.evalFrom_stepNoAppendQuery, qval, hlt, heq0, ↓reduceIte]
          exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
  | _ + 1, memLen, .stepAppendQuery f Q ltN eqN gtN, mem, α => by
    let mem' : Fin (memLen + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) mem (f.eval (α 0))
    let qval := MvPolynomial.eval mem' Q
    have hlt_le := memLen_le_maxMem_real ltN
    have heq_le := memLen_le_maxMem_real eqN
    have hgt_le := memLen_le_maxMem_real gtN
    by_cases hlt : qval < 0
    · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected ltN mem' (α ∘ Fin.succ)
      refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
      · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
            ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
          _ ≤ (ltN.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
          _ ≤ max ltN.maxMem (max eqN.maxMem gtN.maxMem) - memLen := by
            have := hlt_le; have := heq_le; have := hgt_le; omega
      · rw [RealScannerTree.evalFrom_stepAppendQuery, RealScannerTree.evalFrom_stepAppendQuery,
          hβ 0 (Finset.mem_insert_self _ _)]
        simp only [mem', qval, hlt, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦
          hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))
    · by_cases heq0 : qval = 0
      · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected eqN mem' (α ∘ Fin.succ)
        refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
        · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
              ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
            _ ≤ (eqN.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
            _ ≤ max ltN.maxMem (max eqN.maxMem gtN.maxMem) - memLen := by
              have := hlt_le; have := heq_le; have := hgt_le; omega
        · rw [RealScannerTree.evalFrom_stepAppendQuery, RealScannerTree.evalFrom_stepAppendQuery,
            hβ 0 (Finset.mem_insert_self _ _)]
          simp only [mem', qval, hlt, ↓reduceIte]
          dsimp only [mem', qval] at heq0
          simp only [heq0, ↓reduceIte]
          exact heq (β ∘ Fin.succ) fun k hk ↦
            hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))
      · obtain ⟨I, hcard, heq⟩ := realScannerTree_exists_inspected gtN mem' (α ∘ Fin.succ)
        refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
        · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
              ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
            _ ≤ (gtN.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
            _ ≤ max ltN.maxMem (max eqN.maxMem gtN.maxMem) - memLen := by
              have := hlt_le; have := heq_le; have := hgt_le; omega
        · rw [RealScannerTree.evalFrom_stepAppendQuery, RealScannerTree.evalFrom_stepAppendQuery,
            hβ 0 (Finset.mem_insert_self _ _)]
          simp only [mem', qval, hlt, heq0, ↓reduceIte]
          exact heq (β ∘ Fin.succ) fun k hk ↦
            hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))

private theorem zeroTestScannerTree_exists_inspected {F : Type*} [CommSemiring F] :
    ∀ {rem memLen : ℕ} (T : ZeroTestScannerTree F rem memLen) (mem : Fin memLen → F)
      (α : Fin rem → F),
      ∃ I : Finset (Fin rem), I.card ≤ T.maxMem - memLen ∧
        ∀ β : Fin rem → F, (∀ k ∈ I, β k = α k) → T.evalFrom mem β = T.evalFrom mem α
  | 0, _, .done _, _, _ => ⟨∅, by simp, fun _ _ ↦ rfl⟩
  | _ + 1, _, .stepNoAppendNoQuery next, mem, α => by
    obtain ⟨I, hcard, heq⟩ := zeroTestScannerTree_exists_inspected next mem (α ∘ Fin.succ)
    refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, by simpa using hcard, fun β hβ ↦ ?_⟩
    rw [ZeroTestScannerTree.evalFrom_stepNoAppendNoQuery,
      ZeroTestScannerTree.evalFrom_stepNoAppendNoQuery]
    exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
  | _ + 1, memLen, .stepAppendNoQuery f next, mem, α => by
    obtain ⟨I, hcard, heq⟩ :=
      zeroTestScannerTree_exists_inspected next (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ)
    have hmem_le : memLen + 1 ≤ next.maxMem := memLen_le_maxMem_zeroTest next
    refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
    · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
          ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
        _ ≤ (next.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
        _ = next.maxMem - memLen := by have := hmem_le; omega
    · rw [ZeroTestScannerTree.evalFrom_stepAppendNoQuery,
        ZeroTestScannerTree.evalFrom_stepAppendNoQuery, hβ 0 (Finset.mem_insert_self _ _)]
      exact heq (β ∘ Fin.succ) fun k hk ↦
        hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))
  | _ + 1, _, .stepNoAppendQuery Q zN nzN, mem, α => by
    classical
    by_cases hz : MvPolynomial.eval mem Q = 0
    · obtain ⟨I, hcard, heq⟩ := zeroTestScannerTree_exists_inspected zN mem (α ∘ Fin.succ)
      refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_, fun β hβ ↦ ?_⟩
      · simp only [Finset.card_map, ZeroTestScannerTree.maxMem_stepNoAppendQuery]
        have := hcard; omega
      · simp only [ZeroTestScannerTree.evalFrom_stepNoAppendQuery, hz, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
    · obtain ⟨I, hcard, heq⟩ := zeroTestScannerTree_exists_inspected nzN mem (α ∘ Fin.succ)
      refine ⟨I.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_, fun β hβ ↦ ?_⟩
      · simp only [Finset.card_map, ZeroTestScannerTree.maxMem_stepNoAppendQuery]
        have := hcard; omega
      · simp only [ZeroTestScannerTree.evalFrom_stepNoAppendQuery, hz, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦ hβ k.succ (Finset.mem_map_of_mem _ hk)
  | _ + 1, memLen, .stepAppendQuery f Q zN nzN, mem, α => by
    classical
    let mem' : Fin (memLen + 1) → F := Fin.snoc (α := fun _ ↦ F) mem (f.eval (α 0))
    have hz_le := memLen_le_maxMem_zeroTest zN
    have hnz_le := memLen_le_maxMem_zeroTest nzN
    by_cases hz : MvPolynomial.eval mem' Q = 0
    · obtain ⟨I, hcard, heq⟩ := zeroTestScannerTree_exists_inspected zN mem' (α ∘ Fin.succ)
      refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
      · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
            ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
          _ ≤ (zN.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
          _ ≤ max zN.maxMem nzN.maxMem - memLen := by have := hz_le; have := hnz_le; omega
      · rw [ZeroTestScannerTree.evalFrom_stepAppendQuery,
          ZeroTestScannerTree.evalFrom_stepAppendQuery, hβ 0 (Finset.mem_insert_self _ _)]
        simp only [mem', hz, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦
          hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))
    · obtain ⟨I, hcard, heq⟩ := zeroTestScannerTree_exists_inspected nzN mem' (α ∘ Fin.succ)
      refine ⟨insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_, fun β hβ ↦ ?_⟩
      · calc (insert (0 : Fin _) (I.map ⟨Fin.succ, Fin.succ_injective _⟩)).card
            ≤ I.card + 1 := (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map])
          _ ≤ (nzN.maxMem - (memLen + 1)) + 1 := Nat.add_le_add_right hcard 1
          _ ≤ max zN.maxMem nzN.maxMem - memLen := by have := hz_le; have := hnz_le; omega
      · rw [ZeroTestScannerTree.evalFrom_stepAppendQuery,
          ZeroTestScannerTree.evalFrom_stepAppendQuery, hβ 0 (Finset.mem_insert_self _ _)]
        simp only [mem', hz, ↓reduceIte]
        exact heq (β ∘ Fin.succ) fun k hk ↦
          hβ k.succ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hk))

private theorem probScanner_mem_lb_core {α : Type*} {N n ℓ m : ℕ} {S : Set (Fin N → α)}
    (evalS : Fin m → (Fin N → α) → Bool) (w : Fin m → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hacc : ∀ x : Fin N → α, (2 : ℝ) / 3 ≤
      ∑ i : Fin m, @ite _ (evalS i x = true ↔ x ∈ S) (Classical.propDecidable _) (w i) 0)
    (z₀ : Fin N → α) (hz₀ : z₀ ∉ S)
    (I : Fin m → Finset (Fin N)) (hI_card : ∀ i, (I i).card ≤ ℓ)
    (hI_eq : ∀ i (β : Fin N → α), (∀ k ∈ I i, β k = z₀ k) → evalS i β = evalS i z₀)
    (pos : Fin n → Fin N) (hpos : Function.Injective pos)
    (z_fam : Fin n → (Fin N → α)) (hz_in : ∀ r : Fin n, z_fam r ∈ S)
    (hdiff : ∀ (r : Fin n) (k : Fin N), k ≠ pos r → z_fam r k = z₀ k) :
    n ≤ 3 * ℓ := by
  classical
  have hrow (r : Fin n) :
      (1 : ℝ) / 3 ≤ ∑ i : Fin m, if pos r ∈ I i then w i else 0 := by
    have h0 : (2 : ℝ) / 3 ≤ ∑ i : Fin m, if evalS i z₀ = false then w i else 0 := by
      refine (hacc z₀).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [iff_false_right hz₀, Bool.not_eq_true]
    have hr : (2 : ℝ) / 3 ≤ ∑ i : Fin m, if evalS i (z_fam r) = true then w i else 0 := by
      refine (hacc (z_fam r)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [iff_true_right (hz_in r)]
    have hpt (i : Fin m) :
        (if evalS i z₀ = false then w i else 0) + (if evalS i (z_fam r) = true then w i else 0) ≤
          w i + (if pos r ∈ I i then w i else 0) := by
      have hw := (hw_pos i).le
      by_cases hmem : pos r ∈ I i
      · simp only [hmem, ↓reduceIte]
        cases evalS i z₀ <;> cases evalS i (z_fam r) <;> simp <;> linarith
      · have hev_eq : evalS i (z_fam r) = evalS i z₀ :=
          hI_eq i (z_fam r) fun k hk ↦ hdiff r k (fun hkp ↦ hmem (hkp ▸ hk))
        simp only [hmem, ↓reduceIte, add_zero, hev_eq]
        cases evalS i z₀ <;> simp
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hw_sum] at hsum_le
    linarith
  have hsum_r :
      (n : ℝ) * ((1 : ℝ) / 3) ≤
        ∑ r : Fin n, ∑ i : Fin m, if pos r ∈ I i then w i else 0 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hrow r
  rw [Finset.sum_comm] at hsum_r
  have hcol (i : Fin m) :
      (∑ r : Fin n, if pos r ∈ I i then w i else 0) ≤ w i * (ℓ : ℝ) := by
    have hcount :
        (∑ r : Fin n, if pos r ∈ I i then w i else 0) =
          ((Finset.univ.filter fun r : Fin n ↦ pos r ∈ I i).card : ℝ) * w i := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcount, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
    have hcard_le : (Finset.univ.filter fun r : Fin n ↦ pos r ∈ I i).card ≤ (I i).card := by
      rw [← Finset.card_map ⟨pos, hpos⟩]
      exact Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hr).2
    exact_mod_cast hcard_le.trans (hI_card i)
  have htot :
      (∑ i : Fin m, ∑ r : Fin n, if pos r ∈ I i then w i else 0) ≤ (ℓ : ℝ) := by
    calc (∑ i, ∑ r, if pos r ∈ I i then w i else 0)
        ≤ ∑ i : Fin m, w i * (ℓ : ℝ) := Finset.sum_le_sum fun i _ ↦ hcol i
      _ = (∑ i, w i) * (ℓ : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (ℓ : ℝ) := by rw [hw_sum, one_mul]
  have hreal : (n : ℝ) ≤ 3 * (ℓ : ℝ) := by linarith
  exact_mod_cast hreal

/-- Single-coordinate sensitivity bound `n ≤ 3 * ℓ` for bounded-error real scanners. -/
theorem realProbScanner_mem_lb_of_witnesses {N n ℓ t : ℕ}
    {S : Set (Fin N → ℝ)} {P : RealProbScanner N} (hP : IsLTRealProbScanner P ℓ t S)
    (z₀ : Fin N → ℝ) (hz₀ : z₀ ∉ S)
    (pos : Fin n → Fin N) (hpos : Function.Injective pos)
    (z_fam : Fin n → (Fin N → ℝ)) (hz_in : ∀ r : Fin n, z_fam r ∈ S)
    (hdiff : ∀ (r : Fin n) (k : Fin N), k ≠ pos r → z_fam r k = z₀ k) :
    n ≤ 3 * ℓ := by
  choose I hI_card hI_eq using fun i : Fin P.numScanners ↦
    realScannerTree_exists_inspected (P.scanners i) Fin.elim0 z₀
  exact probScanner_mem_lb_core (fun i ↦ (P.scanners i).eval) P.weights P.weights_pos
    P.sum_weights hP.2 z₀ hz₀ I (fun i ↦ (hI_card i).trans (by simpa using (hP.1 i).1))
    hI_eq pos hpos z_fam hz_in hdiff

/-- Single-coordinate sensitivity bound `n ≤ 3 * ℓ` for bounded-error zero-test scanners. -/
theorem zeroTestProbScanner_mem_lb_of_witnesses {F : Type*} [CommSemiring F]
    {N n ℓ t : ℕ} {S : Set (Fin N → F)} {P : ZeroTestProbScanner F N}
    (hP : IsLTZeroTestProbScanner P ℓ t S)
    (z₀ : Fin N → F) (hz₀ : z₀ ∉ S)
    (pos : Fin n → Fin N) (hpos : Function.Injective pos)
    (z_fam : Fin n → (Fin N → F)) (hz_in : ∀ r : Fin n, z_fam r ∈ S)
    (hdiff : ∀ (r : Fin n) (k : Fin N), k ≠ pos r → z_fam r k = z₀ k) :
    n ≤ 3 * ℓ := by
  choose I hI_card hI_eq using fun i : Fin P.numScanners ↦
    zeroTestScannerTree_exists_inspected (P.scanners i) Fin.elim0 z₀
  exact probScanner_mem_lb_core (fun i ↦ (P.scanners i).eval) P.weights P.weights_pos
    P.sum_weights hP.2 z₀ hz₀ I (fun i ↦ (hI_card i).trans (by simpa using (hP.1 i).1))
    hI_eq pos hpos z_fam hz_in hdiff

/-! #### Corollaries 7.3 & 7.4 (`main.tex:2205-2236`) -/

private theorem concatVec_update_fst_ne {F : Type*} {n : ℕ} [DecidableEq (Fin n)]
    (α β : Fin n → F) (r : Fin n) (v : F) (k : Fin (2 * n))
    (hk : k ≠ Fin.cast (two_mul n).symm (Fin.castAdd n r)) :
    concatVec (Function.update α r v) β k = concatVec α β k := by
  obtain ⟨w, rfl⟩ := (sumFinEquivFin2n n).surjective k
  rcases w with i | j
  · have hir : i ≠ r := fun heq ↦ hk (heq ▸ rfl)
    simp [hir]
  · simp

/-- Equivalence between `epsL2DistScannerSet n ε` and `xyEquivFin2n ℝ n '' S(EQ_{n, ε^2})`. -/
theorem epsL2DistScannerSet_eq_image_thresholdSetXY {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    epsL2DistScannerSet n ε =
      xyEquivFin2n ℝ n '' thresholdSetXY (epsEqPoly ℝ n (ε ^ 2)) := by
  ext z
  simp only [mem_epsL2DistScannerSet, mem_image, mem_thresholdSetXY, evalXY_epsEqPoly]
  refine ⟨fun hz ↦ ⟨(xyEquivFin2n ℝ n).symm z, ?_, (xyEquivFin2n ℝ n).apply_symm_apply z⟩,
    fun ⟨u, hu, huz⟩ ↦ ?_⟩
  · rw [sub_nonpos, ← Real.sqrt_le_sqrt_iff (sq_nonneg ε)]
    rwa [Real.sqrt_sq hε]
  · subst huz
    rw [(xyEquivFin2n ℝ n).symm_apply_apply]
    rw [sub_nonpos] at hu
    calc Real.sqrt (∑ i : Fin n, (u.1 i - u.2 i) ^ 2)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hu
      _ = ε := Real.sqrt_sq hε

/-- **Corollary 7.3, part 1 (`cor:scanner-lb`, `main.tex:2205-2212`)**. -/
theorem scanner_lb_epsL2Dist {n ℓ t : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {P : RealProbScanner (2 * n)} (hP : IsLTRealProbScanner P ℓ t (epsL2DistScannerSet n ε)) :
    2 * n ≤ ℓ + t := by
  rw [epsL2DistScannerSet_eq_image_thresholdSetXY hε.le] at hP
  have hpcc : (2 * n : ℕ∞) ≤ pccReal (thresholdSetXY (epsEqPoly ℝ n (ε ^ 2))) :=
    le_of_eq (pccReal_dccReal_epsEqPoly hn (sq_pos_of_pos hε)).1.symm
  have hle := scanner_to_communication_real hpcc hP
  exact_mod_cast hle

/-- **Corollary 7.3, part 2 over $\mathbb{R}$ (`cor:scanner-lb`, `main.tex:2205-2212`)**. -/
theorem scanner_lb_bichromaticCollision_real {n ℓ t : ℕ} (hn : 2 ≤ n)
    {P : RealProbScanner (2 * n)}
    (hP : IsLTRealProbScanner P ℓ t (bichromaticCollisionScannerSet ℝ n)) :
    (n + 2) / 3 ≤ ℓ + t := by
  classical
  let z₀ : Fin (2 * n) → ℝ := concatVec (fun _ ↦ 0) (fun _ ↦ 1)
  let pos : Fin n → Fin (2 * n) := fun r ↦ Fin.cast (two_mul n).symm (Fin.castAdd n r)
  have hpos : Function.Injective pos := fun a b hab ↦
    Fin.castAdd_injective n n ((Fin.cast_injective _) hab)
  let z_fam : Fin n → (Fin (2 * n) → ℝ) :=
    fun r ↦ concatVec (Function.update (fun _ ↦ (0 : ℝ)) r 1) (fun _ ↦ 1)
  have hz₀ : z₀ ∉ bichromaticCollisionScannerSet ℝ n := by
    simp [mem_bichromaticCollisionScannerSet_iff, z₀]
  have hz_in (r : Fin n) : z_fam r ∈ bichromaticCollisionScannerSet ℝ n := by
    rw [mem_bichromaticCollisionScannerSet_iff]
    simp only [z_fam, xyEquivFin2n_symm_concatVec]
    exact ⟨r, ⟨0, by have := hn; omega⟩, by simp⟩
  have h3 := realProbScanner_mem_lb_of_witnesses hP z₀ hz₀ pos hpos z_fam hz_in
    fun r k hk ↦ concatVec_update_fst_ne _ _ r 1 k hk
  have := h3; omega

/-- **Corollary 7.3, part 2 over $\mathbb{C}$ (`cor:scanner-lb`, `main.tex:2205-2212`)**. -/
theorem scanner_lb_bichromaticCollision_complex {n ℓ t : ℕ} (hn : 2 ≤ n)
    {P : ComplexProbScanner (2 * n)}
    (hP : IsLTZeroTestProbScanner P ℓ t (bichromaticCollisionScannerSet ℂ n)) :
    (n + 2) / 3 ≤ ℓ + t := by
  classical
  let z₀ : Fin (2 * n) → ℂ := concatVec (fun _ ↦ 0) (fun _ ↦ 1)
  let pos : Fin n → Fin (2 * n) := fun r ↦ Fin.cast (two_mul n).symm (Fin.castAdd n r)
  have hpos : Function.Injective pos := fun a b hab ↦
    Fin.castAdd_injective n n ((Fin.cast_injective _) hab)
  let z_fam : Fin n → (Fin (2 * n) → ℂ) :=
    fun r ↦ concatVec (Function.update (fun _ ↦ (0 : ℂ)) r 1) (fun _ ↦ 1)
  have hz₀ : z₀ ∉ bichromaticCollisionScannerSet ℂ n := by
    simp [mem_bichromaticCollisionScannerSet_iff, z₀]
  have hz_in (r : Fin n) : z_fam r ∈ bichromaticCollisionScannerSet ℂ n := by
    rw [mem_bichromaticCollisionScannerSet_iff]
    simp only [z_fam, xyEquivFin2n_symm_concatVec]
    exact ⟨r, ⟨0, by have := hn; omega⟩, by simp⟩
  have h3 := zeroTestProbScanner_mem_lb_of_witnesses hP z₀ hz₀ pos hpos z_fam hz_in
    fun r k hk ↦ concatVec_update_fst_ne _ _ r 1 k hk
  have := h3; omega

/-- **Corollary 7.3 (`cor:scanner-lb`, bundled statement, `main.tex:2205-2212`)**. -/
theorem scanner_lb_epsL2_and_collision {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∀ (ℓ t : ℕ) (P : RealProbScanner (2 * n)),
      IsLTRealProbScanner P ℓ t (epsL2DistScannerSet n ε) → 2 * n ≤ ℓ + t) ∧
    (∀ (ℓ t : ℕ) (P : RealProbScanner (2 * n)),
      IsLTRealProbScanner P ℓ t (bichromaticCollisionScannerSet ℝ n) → (n + 2) / 3 ≤ ℓ + t) ∧
    (∀ (ℓ t : ℕ) (P : ComplexProbScanner (2 * n)),
      IsLTZeroTestProbScanner P ℓ t (bichromaticCollisionScannerSet ℂ n) →
        (n + 2) / 3 ≤ ℓ + t) :=
  ⟨fun _ _ _ h ↦ scanner_lb_epsL2Dist hn hε h,
   fun _ _ _ h ↦ scanner_lb_bichromaticCollision_real hn h,
   fun _ _ _ h ↦ scanner_lb_bichromaticCollision_complex hn h⟩

/-- **Corollary 7.4, part 1 (`cor:scanner-lb-gcd`, `main.tex:2226-2236`)**. -/
theorem scanner_lb_gcd_complex {n ℓ t : ℕ} (hn : 2 ≤ n)
    {P : ComplexProbScanner (2 * n)}
    (hP : IsLTZeroTestProbScanner P ℓ t (gcdNontrivialScannerSet n)) :
    (n + 2) / 3 ≤ ℓ + t := by
  rw [gcdNontrivialScannerSet_eq_bichromaticCollision] at hP
  exact scanner_lb_bichromaticCollision_complex hn hP

/-- **Corollary 7.4, part 2 (`cor:scanner-lb-gcd`, `main.tex:2226-2236`)**. -/
theorem scanner_lb_resultant_complex {n ℓ t : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {P : ComplexProbScanner (2 * n)}
    (hP : IsLTZeroTestProbScanner P ℓ t (resultantEqScannerSet n (ε : ℂ))) :
    max ((n + 2) / 3) (2 * (n - 3)) ≤ ℓ + t := by
  classical
  refine max_le ?_ ?_
  · have hex_a : ∃ a : ℝ, 0 ≤ a ∧ a ^ n = ε := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ n) (Set.Icc 0 (ε + 1)) :=
        (continuous_pow n).continuousOn
      have h1_le : ε + 1 ≤ (ε + 1) ^ n := by
        calc ε + 1 = (ε + 1) ^ 1 := (pow_one _).symm
          _ ≤ (ε + 1) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
      have hmem : ε ∈ Set.Icc ((0 : ℝ) ^ n) ((ε + 1) ^ n) := by
        rw [zero_pow (by omega)]; exact ⟨hε.le, by linarith⟩
      obtain ⟨a, ha_in, ha_pow⟩ := intermediate_value_Icc (by linarith) hcont hmem
      exact ⟨a, ha_in.1, ha_pow⟩
    obtain ⟨a, _, ha_pow⟩ := hex_a
    let b : ℝ := ε + 2
    have hb_pos : 0 < b := by dsimp [b]; linarith
    have hb_gt1 : 1 < b := by dsimp [b]; linarith
    let u_val : ℂ := ((a / b ^ (n - 1) : ℝ) : ℂ)
    let α₀ : Fin n → ℂ := fun _ ↦ (b : ℂ)
    let β₀ : Fin n → ℂ := fun _ ↦ 0
    let z₀ : Fin (2 * n) → ℂ := concatVec α₀ β₀
    let pos : Fin n → Fin (2 * n) := fun r ↦ Fin.cast (two_mul n).symm (Fin.castAdd n r)
    have hpos : Function.Injective pos := fun x y hxy ↦
      Fin.castAdd_injective n n ((Fin.cast_injective _) hxy)
    let z_fam : Fin n → (Fin (2 * n) → ℂ) :=
      fun r ↦ concatVec (Function.update α₀ r u_val) β₀
    have hz₀ : z₀ ∉ resultantEqScannerSet n (ε : ℂ) := by
      rw [resultantEqScannerSet_eq_image_zeroSetXY_epsSiPoly]
      change xyEquivFin2n ℂ n (α₀, β₀) ∉ xyEquivFin2n ℂ n '' zeroSetXY (epsSiPoly ℂ n (ε : ℂ))
      rw [(xyEquivFin2n ℂ n).injective.mem_set_image]
      simp only [mem_zeroSetXY, evalXY_epsSiPoly, α₀, β₀, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul, ← sq, sub_eq_zero]
      rw [← Complex.ofReal_pow, Complex.ofReal_inj]
      have hn2 : 1 ≤ n ^ 2 := Nat.pow_pos (by omega)
      have hge : b ≤ b ^ (n ^ 2) := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ (n ^ 2) := pow_le_pow_right₀ hb_gt1.le hn2
      dsimp [b] at hge
      linarith
    have hz_in (r : Fin n) : z_fam r ∈ resultantEqScannerSet n (ε : ℂ) := by
      rw [resultantEqScannerSet_eq_image_zeroSetXY_epsSiPoly]
      change xyEquivFin2n ℂ n (Function.update α₀ r u_val, β₀) ∈
        xyEquivFin2n ℂ n '' zeroSetXY (epsSiPoly ℂ n (ε : ℂ))
      rw [(xyEquivFin2n ℂ n).injective.mem_set_image]
      simp only [mem_zeroSetXY, evalXY_epsSiPoly, β₀, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, sub_eq_zero]
      have hprod_r : (∏ i : Fin n, Function.update α₀ r u_val i) = (a : ℂ) := by
        rw [Finset.prod_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase]
        have herase_card : ((Finset.univ : Finset (Fin n)).erase r).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        have hprod_rest :
            (∏ i ∈ (Finset.univ : Finset (Fin n)).erase r, α₀ i) = ((b ^ (n - 1) : ℝ) : ℂ) := by
          simp [α₀, Finset.prod_const, herase_card]
        rw [hprod_rest]
        dsimp [u_val]
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero _ hb_pos.ne')]
      rw [Finset.prod_pow, hprod_r, ← Complex.ofReal_pow, ha_pow]
    have h3 := zeroTestProbScanner_mem_lb_of_witnesses hP z₀ hz₀ pos hpos z_fam hz_in
      fun r k hk ↦ concatVec_update_fst_ne _ _ r u_val k hk
    have := h3; omega
  · rw [resultantEqScannerSet_eq_image_zeroSetXY_epsSiPoly] at hP
    have hpcc := pccComplex_epsSiPoly_ge hn (Complex.ofReal_ne_zero.mpr hε.ne')
    have hle := scanner_to_communication_complex hpcc hP
    exact_mod_cast hle

/-- **Corollary 7.4 (`cor:scanner-lb-gcd`, bundled statement, `main.tex:2226-2236`)**. -/
theorem scanner_lb_gcd_and_resultant {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∀ (ℓ t : ℕ) (P : ComplexProbScanner (2 * n)),
      IsLTZeroTestProbScanner P ℓ t (gcdNontrivialScannerSet n) → (n + 2) / 3 ≤ ℓ + t) ∧
    (∀ (ℓ t : ℕ) (P : ComplexProbScanner (2 * n)),
      IsLTZeroTestProbScanner P ℓ t (resultantEqScannerSet n (ε : ℂ)) →
        max ((n + 2) / 3) (2 * (n - 3)) ≤ ℓ + t) :=
  ⟨fun _ _ _ h ↦ scanner_lb_gcd_complex hn h,
   fun _ _ _ h ↦ scanner_lb_resultant_complex hn hε h⟩


end Papers.arxiv_2609_17082
