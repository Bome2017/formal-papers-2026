module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Prime.Infinite
public import Papers.arxiv_2609_37578.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Inner PID Syndrome

Formalizes Section 3.1 (A Polynomial-Time Inner PID Syndrome) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- `permSignature`, `vtSyndromeMod`, `singlePIDSyndrome`: binary signature $\alpha(\pi)$,
  modulo-$n$ VT syndrome $\mathrm{VT}_n$, and single-PID syndrome $\nu_n(\pi)$.
- `singlePIDSyndrome_eq_of_common_one_pid`, `singlePIDSyndrome_fiber_isPIDCode_one`,
  `card_singlePID_parents_in_fiber_le_one`: single-PID correction of every $\nu_n$-fiber
  (`lem:single-pid-partition`).
- `pidResidualGraph`, `residualParentBound`, `card_residual_pidParents_le`,
  `residualDegreeBound`, `residualDegreeBound_le`, `pidResidualGraph_degree_le`: residual
  confusability graph $G_{n,t}(v)$, parent-list bound $L_{n,t}$ (`lem:residual-parent-list`),
  and residual degree bound $K_{n,t}$ (`cor:residual-degree`).
- `baseQPoly`, `baseQEval`, `baseQPoly_injOn`, `natDegree_baseQPoly_le`, `localFingerprintPoint`,
  `localFingerprintColor`, `localFingerprintColor_proper`, `localFingerprintColoring`:
  general local algebraic fingerprint coloring (`lem:local-fingerprint`).
- `nextPrimeGt`, `twoStageQ0`, `twoStageQ1`, `twoStageFingerprintColor`,
  `twoStageFingerprintColor_proper`: reusable two-stage Bertrand-prime fingerprint compression.
- `lehmerRank`, `lehmerRank_injective`, `lehmerRankEquiv`, `pidQ0`, `pidQ1`,
  `innerPIDSyndrome`, `innerPIDSpaceCard`, `innerPIDConst`, `innerPIDSyndrome_fiber_isPIDCode`,
  `innerPIDSpaceCard_lt`, `innerPIDDecode`, `innerPIDDecode_eq_some`: inner PID syndrome
  $\kappa_{n,t}$, cardinality bounds, $t$-PID correction, and explicit decoder
  (`thm:inner-pid-syndrome`).

## Source correspondence

- `main_paper/pid.tex` (`eq:single-pid-syndrome`, `lem:single-pid-partition`,
  `lem:residual-parent-list`, `cor:residual-degree`, `lem:local-fingerprint`,
  `thm:inner-pid-syndrome`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Binary Signature and Single-PID Syndrome (`eq:single-pid-syndrome`) -/

/-- Binary signature $\alpha(\pi) \in \{0, 1\}^{n-1}$ of a permutation $\pi \in \mathcal{S}_n$,
with $\alpha(\pi)_i = \mathbf{1}\{\pi(i) < \pi(i+1)\}$. -/
def permSignature {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n - 1) → ZMod 2 :=
  fun i ↦ if π ⟨i.val, by omega⟩ < π ⟨i.val + 1, by omega⟩ then 1 else 0

@[simp]
lemma permSignature_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    permSignature π i = if π ⟨i.val, by omega⟩ < π ⟨i.val + 1, by omega⟩ then 1 else 0 := rfl

/-- Modulo-$n$ Varshamov–Tenengolts syndrome
$\mathrm{VT}_n(x) = \sum_{i=1}^{n-1} i x_i \pmod n$ on `Fin (n - 1) → ZMod 2`. -/
def vtSyndromeMod (n : ℕ) (x : Fin (n - 1) → ZMod 2) : ZMod n :=
  (TauCeti.vtSyndrome 1 x : ZMod n)

/-- Single-PID signature syndrome
$\nu_n(\pi) = (\mathrm{VT}_n(\alpha(\pi)), \mathrm{VT}_n(\alpha(\pi^{-1}))) \in \mathbb{Z}_n^2$
(`eq:single-pid-syndrome`). -/
def singlePIDSyndrome (n : ℕ) (π : Equiv.Perm (Fin n)) : ZMod n × ZMod n :=
  (vtSyndromeMod n (permSignature π), vtSyndromeMod n (permSignature π⁻¹))

/-! ### 2. Single-PID Correction of $\nu_n$-Fibers (`lem:single-pid-partition`) -/

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb; exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

private lemma delPID_lt_iff {m s : ℕ} (π : Equiv.Perm (Fin m)) (I : Finset (Fin m))
    (hI : I.card = s) (hIc : Iᶜ.card = m - s) (a b : Fin (m - s)) :
    (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) a <
      (finCongr (congrArg (m - ·) hI)).permCongr (delPID I π) b ↔
    π (Iᶜ.orderEmbOfFin hIc a) < π (Iᶜ.orderEmbOfFin hIc b) := by
  have hIc' : Iᶜ.card = m - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  change delPID I π ((finCongr (congrArg (m - ·) hI)).symm a) <
    delPID I π ((finCongr (congrArg (m - ·) hI)).symm b) ↔ _
  rw [delPID_def, std_lt_iff_of_injective (delSID_injective I π.injective)]
  simp only [delSID_apply]
  rw [orderEmbOfFin_cast Iᶜ hIc' hIc ((finCongr (congrArg (m - ·) hI)).symm a) a rfl,
    orderEmbOfFin_cast Iᶜ hIc' hIc ((finCongr (congrArg (m - ·) hI)).symm b) b rfl]

private lemma nat_mul_add_inj {q a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < q) (hb₂ : b₂ < q)
    (h : a₁ * q + b₁ = a₂ * q + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | he | hgt
    · have := Nat.mul_le_mul_right q hlt; rw [Nat.succ_mul] at this; omega
    · exact he
    · have := Nat.mul_le_mul_right q hgt; rw [Nat.succ_mul] at this; omega
  exact ⟨ha, by rw [ha] at h; omega⟩

private lemma val_succAbove_of_lt {m : ℕ} {a : Fin (m + 1)} {r : Fin m} (h : r.val < a.val) :
    (a.succAbove r).val = r.val := by
  rw [Fin.succAbove_of_castSucc_lt a r (Fin.lt_def.mpr h), Fin.val_castSucc]

private lemma val_succAbove_of_ge {m : ℕ} {a : Fin (m + 1)} {r : Fin m} (h : a.val ≤ r.val) :
    (a.succAbove r).val = r.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc a r (Fin.le_def.mpr h), Fin.val_succ]

private lemma lt_succAbove_iff_le {m : ℕ} (a : Fin (m + 1)) (r : Fin m) :
    a < a.succAbove r ↔ a.val ≤ r.val := by
  rw [Fin.lt_def]; rcases lt_or_ge r.val a.val with h | h
  · rw [val_succAbove_of_lt h]; omega
  · rw [val_succAbove_of_ge h]; omega

private lemma succAbove_lt_iff_lt {m : ℕ} (a : Fin (m + 1)) (r : Fin m) :
    a.succAbove r < a ↔ r.val < a.val := by
  rw [Fin.lt_def]; rcases lt_or_ge r.val a.val with h | h
  · rw [val_succAbove_of_lt h]
  · rw [val_succAbove_of_ge h]; omega

private def delOne {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1)) :
    Equiv.Perm (Fin m) :=
  std (fun i : Fin m ↦ π (p.succAbove i))

private lemma succAbove_delOne {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1))
    (i : Fin m) : (π p).succAbove (delOne π p i) = π (p.succAbove i) := by
  let a : Fin (m + 1) := π p
  let S : Finset (Fin (m + 1)) := {a}ᶜ
  have hS : S.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  have hmem : ∀ j : Fin m, π (p.succAbove j) ∈ S := fun j ↦
    Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun h ↦ Fin.succAbove_ne p j (π.injective h))
  let f : Fin m → Fin m := fun j ↦ (S.orderIsoOfFin hS).symm ⟨π (p.succAbove j), hmem j⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have h1 := congrArg (fun x : Fin m ↦ ((S.orderIsoOfFin hS) x).val) h
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact Fin.succAbove_right_injective (π.injective h1)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_app : ∀ j : Fin m, a.succAbove (σ j) = π (p.succAbove j) := fun j ↦ by
    have hord := Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb a
    have h1 : a.succAbove (σ j) = S.orderEmbOfFin hS (f j) := by
      change a.succAboveOrderEmb (f j) = S.orderEmbOfFin hS (f j); rw [hord]
    rw [h1]
    exact congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨π (p.succAbove j), hmem j⟩)
  have hσ_eq : σ = delOne π p := eq_std_of_lt_iff (π.injective.comp Fin.succAbove_right_injective)
    fun j₁ j₂ ↦ by
      simp only [Function.comp_apply]
      rw [← Fin.succAbove_lt_succAbove_iff (p := a), hσ_app, hσ_app]
  rw [← hσ_eq]; exact hσ_app i

private lemma delOne_inv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1)) :
    (delOne π p)⁻¹ = delOne π⁻¹ (π p) := by
  have hstep : ∀ k : Fin m, π⁻¹ ((π p).succAbove k) = p.succAbove ((delOne π p)⁻¹ k) := fun k ↦ by
    simpa using congrArg (⇑π⁻¹) (succAbove_delOne π p ((delOne π p)⁻¹ k))
  exact eq_std_of_lt_iff (π⁻¹.injective.comp Fin.succAbove_right_injective) fun i j ↦ by
    simp only [Function.comp_apply, hstep, Fin.succAbove_lt_succAbove_iff]

private lemma delOne_revPerm_mul {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1)) :
    delOne (Fin.revPerm * π) p = Fin.revPerm * delOne π p := by
  symm
  exact eq_std_of_lt_iff ((Fin.revPerm * π).injective.comp Fin.succAbove_right_injective)
    fun i j ↦ by
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      rw [← Fin.succAbove_lt_succAbove_iff (p := π p), succAbove_delOne, succAbove_delOne]

private lemma permSignature_revPerm_mul_eq {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    (h : permSignature π = permSignature σ) :
    permSignature (Fin.revPerm * π) = permSignature (Fin.revPerm * σ) := by
  funext i; have hi := congrFun h i
  simp only [permSignature_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at hi ⊢
  have hneπ : π ⟨i.val, by omega⟩ ≠ π ⟨i.val + 1, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val (π.injective heq); dsimp at this; omega
  have hneσ : σ ⟨i.val, by omega⟩ ≠ σ ⟨i.val + 1, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
  rcases lt_or_gt_of_ne hneπ with h1 | h1 <;> rcases lt_or_gt_of_ne hneσ with h2 | h2
  · simp [lt_asymm h1, lt_asymm h2]
  · simp [h1, lt_asymm h2] at hi
  · simp [lt_asymm h1, h2] at hi
  · simp [h1, h2]

private lemma mem_pidDescendantsExact_one_iff {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (ρ : Equiv.Perm (Fin m)) :
    ρ ∈ pidDescendantsExact 1 π ↔ ∃ p : Fin (m + 1), delOne π p = ρ := by
  have hdel_eq : ∀ (p : Fin (m + 1)) (h1 : ({p} : Finset (Fin (m + 1))).card = 1),
      (finCongr (congrArg (m + 1 - ·) h1)).permCongr (delPID {p} π) = delOne π p := fun p h1 ↦ by
    have hIc : ({p}ᶜ : Finset (Fin (m + 1))).card = m := by
      rw [Finset.card_compl, Fintype.card_fin, h1]; omega
    exact eq_std_of_lt_iff (π.injective.comp Fin.succAbove_right_injective) fun a b ↦ by
      rw [delPID_lt_iff π {p} h1 hIc a b,
        Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb p]; rfl
  rw [mem_pidDescendantsExact_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩; obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hI; exact ⟨p, (hdel_eq p hI).symm⟩
  · rintro ⟨p, rfl⟩; exact ⟨{p}, Finset.card_singleton p, hdel_eq p (Finset.card_singleton p)⟩

private lemma exists_deleteAt_permSignature_delOne {k : ℕ} (π : Equiv.Perm (Fin (k + 2)))
    (p : Fin (k + 2)) :
    ∃ d : Fin (k + 1), permSignature (delOne π p) = TauCeti.deleteAt (permSignature π) d := by
  have hsig_del : ∀ i : Fin k, permSignature (delOne π p) i =
      if π (p.succAbove i.castSucc) < π (p.succAbove i.succ) then 1 else 0 := fun i ↦ by
    have hiff : delOne π p ⟨i.val, by omega⟩ < delOne π p ⟨i.val + 1, by omega⟩ ↔
        π (p.succAbove i.castSucc) < π (p.succAbove i.succ) := by
      rw [← Fin.succAbove_lt_succAbove_iff (p := π p), succAbove_delOne, succAbove_delOne]; rfl
    simp [permSignature_apply, hiff]
  have hcommon : ∀ (d : Fin (k + 1)) (i : Fin k),
      (i.val < d.val → i.val + 1 < p.val) → (d.val ≤ i.val → p.val ≤ i.val) →
      permSignature (delOne π p) i = TauCeti.deleteAt (permSignature π) d i := fun d i hlt hge ↦ by
    rw [hsig_del i, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, permSignature_apply]
    rcases lt_or_ge i.val d.val with hi | hi
    · have := hlt hi; have hdi := val_succAbove_of_lt hi
      have h1 : p.succAbove i.castSucc = ⟨i.val, by omega⟩ :=
        Fin.ext (val_succAbove_of_lt (by simp; omega))
      have h2 : p.succAbove i.succ = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (val_succAbove_of_lt (by simp; omega))
      simp only [h1, h2, hdi]
    · have := hge hi; have hdi := val_succAbove_of_ge hi
      have h1 : p.succAbove i.castSucc = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (val_succAbove_of_ge (by simp; omega))
      have h2 : p.succAbove i.succ = ⟨i.val + 2, by omega⟩ :=
        Fin.ext (val_succAbove_of_ge (by simp; omega))
      simp only [h1, h2, hdi]
  by_cases hp0 : p.val = 0
  · exact ⟨⟨0, by omega⟩, funext fun i ↦ hcommon _ i (by dsimp; omega) (by dsimp; omega)⟩
  · by_cases hplast : p.val = k + 1
    · exact ⟨⟨k, by omega⟩, funext fun i ↦ hcommon _ i (by dsimp; omega) (by dsimp; omega)⟩
    · have hp_lt : p.val < k + 1 := by omega
      let a0 : Fin (k + 2) := ⟨p.val - 1, by omega⟩
      let a2 : Fin (k + 2) := ⟨p.val + 1, by omega⟩
      have hor : (π a0 < π p ↔ π a0 < π a2) ∨ (π p < π a2 ↔ π a0 < π a2) := by
        by_cases h3 : π a0 < π a2
        · by_cases h1 : π a0 < π p
          · exact Or.inl (iff_of_true h1 h3)
          · by_cases h2 : π p < π a2
            · exact Or.inr (iff_of_true h2 h3)
            · exact absurd (le_trans (not_lt.mp h2) (not_lt.mp h1)) (not_le.mpr h3)
        · by_cases h1 : π a0 < π p
          · exact Or.inr (iff_of_false (fun h2 ↦ h3 (lt_trans h1 h2)) h3)
          · exact Or.inl (iff_of_false h1 h3)
      have hmid : ∀ i : Fin k, i.val = p.val - 1 →
          p.succAbove i.castSucc = a0 ∧ p.succAbove i.succ = a2 := fun i hi ↦
        ⟨Fin.ext (by rw [val_succAbove_of_lt (by simp; omega)]; simp [a0, hi]),
         Fin.ext (by rw [val_succAbove_of_ge (by simp; omega)]; simp [a2, hi]; omega)⟩
      rcases hor with hmatch | hmatch
      · refine ⟨⟨p.val, hp_lt⟩, funext fun i ↦ ?_⟩
        by_cases hi : i.val = p.val - 1
        · rw [hsig_del i, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, permSignature_apply]
          have hdi : ((⟨p.val, hp_lt⟩ : Fin (k + 1)).succAbove i).val = p.val - 1 := by
            rw [val_succAbove_of_lt (by dsimp; omega), hi]
          have ⟨h1, h2⟩ := hmid i hi
          rw [h1, h2, show (⟨_, _⟩ : Fin (k + 2)) = a0 from Fin.ext hdi,
            show (⟨_, _⟩ : Fin (k + 2)) = p from Fin.ext (by dsimp; omega)]
          simp [hmatch]
        · exact hcommon _ i (by dsimp; omega) (by dsimp; omega)
      · refine ⟨⟨p.val - 1, by omega⟩, funext fun i ↦ ?_⟩
        by_cases hi : i.val = p.val - 1
        · rw [hsig_del i, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, permSignature_apply]
          have hdi : ((⟨p.val - 1, by omega⟩ : Fin (k + 1)).succAbove i).val = p.val := by
            rw [val_succAbove_of_ge (by dsimp; omega), hi]; omega
          have ⟨h1, h2⟩ := hmid i hi
          rw [h1, h2, show (⟨_, _⟩ : Fin (k + 2)) = p from Fin.ext hdi,
            show (⟨_, _⟩ : Fin (k + 2)) = a2 from Fin.ext (by dsimp [a2]; omega)]
          simp [hmatch]
        · exact hcommon _ i (by dsimp; omega) (by dsimp; omega)

private lemma delOne_eq_imp_dist_le_and_eq_of_lt_inc {m : ℕ} {π σ : Equiv.Perm (Fin (m + 1))}
    {p q : Fin (m + 1)} (hpq : p < q) (hdel : delOne π p = delOne σ q)
    (hsig : permSignature π = permSignature σ)
    (hdir : (π p).val ≤ (delOne π p ⟨p.val, by have : p.val < q.val := hpq; omega⟩).val) :
    q.val - p.val ≤ Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) ∧
      (q.val - p.val = Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) → π = σ) := by
  let ρ : Equiv.Perm (Fin m) := delOne π p
  let a : Fin (m + 1) := π p
  let b : Fin (m + 1) := σ q
  have hp_lt_q : p.val < q.val := hpq
  have hπ : ∀ i : Fin m, a.succAbove (ρ i) = π (p.succAbove i) := succAbove_delOne π p
  have hσ : ∀ i : Fin m, b.succAbove (ρ i) = σ (q.succAbove i) := fun i ↦ by
    change (σ q).succAbove (delOne π p i) = _; rw [hdel]; exact succAbove_delOne σ q i
  have hsig' : ∀ k : ℕ, (hk : k + 1 < m + 1) →
      (π ⟨k, by omega⟩ < π ⟨k + 1, hk⟩ ↔ σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩) := fun k hk ↦ by
    have h := congrFun hsig ⟨k, by omega⟩; simp only [permSignature_apply] at h
    by_cases h1 : π ⟨k, by omega⟩ < π ⟨k + 1, hk⟩ <;>
      by_cases h2 : σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ <;> simp [h1, h2] at h ⊢
  have hσ_mid : ∀ k : ℕ, (hk : k < q.val) →
      σ ⟨k, by omega⟩ = b.succAbove (ρ ⟨k, by omega⟩) := fun k hk ↦
    (congrArg σ (Fin.ext (val_succAbove_of_lt (a := q) (r := ⟨k, by omega⟩)
      (by dsimp; omega))).symm).trans (hσ _).symm
  have hπ_mid : ∀ k : ℕ, (hk1 : p.val ≤ k) → (hk2 : k < m) →
      π ⟨k + 1, by omega⟩ = a.succAbove (ρ ⟨k, hk2⟩) := fun k hk1 hk2 ↦
    (congrArg π (Fin.ext (val_succAbove_of_ge (a := p) (r := ⟨k, hk2⟩)
      (by dsimp; omega))).symm).trans (hπ _).symm
  have hinc : ∀ k : ℕ, p.val ≤ k → (hk : k + 1 < q.val) →
      ρ ⟨k, by omega⟩ < ρ ⟨k + 1, by omega⟩ := by
    intro k hpk
    induction k, hpk using Nat.le_induction with
    | base =>
      intro hk
      have hpa : π ⟨p.val, by omega⟩ < π ⟨p.val + 1, by omega⟩ := by
        rw [show (⟨p.val, by omega⟩ : Fin (m + 1)) = p from Fin.ext rfl,
          hπ_mid p.val le_rfl (by omega)]
        exact (lt_succAbove_iff_le a _).mpr hdir
      have hsb := (hsig' p.val (by omega)).mp hpa
      rwa [hσ_mid p.val hp_lt_q, hσ_mid (p.val + 1) hk, Fin.succAbove_lt_succAbove_iff] at hsb
    | succ k hpk ih =>
      intro hk
      have h1 := hsig' (k + 1) (by omega)
      rw [hπ_mid k hpk (by omega), hπ_mid (k + 1) (by omega) (by omega),
        hσ_mid (k + 1) (by omega), hσ_mid (k + 2) hk,
        Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff] at h1
      exact h1.mp (ih (by omega))
  have hlast : (ρ ⟨q.val - 1, by omega⟩).val < b.val := by
    have hπq : π ⟨q.val - 1, by omega⟩ < π ⟨q.val - 1 + 1, by omega⟩ := by
      by_cases h1step : p.val + 1 = q.val
      · rw [show (⟨q.val - 1, by omega⟩ : Fin (m + 1)) = p from Fin.ext (by dsimp; omega),
          show (⟨q.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨p.val + 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hπ_mid p.val le_rfl (by omega)]
        exact (lt_succAbove_iff_le a _).mpr hdir
      · have hpa : π ⟨q.val - 1, by omega⟩ = a.succAbove (ρ ⟨q.val - 2, by omega⟩) := by
          convert hπ_mid (q.val - 2) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
        rw [hpa, hπ_mid (q.val - 1) (by omega) (by omega), Fin.succAbove_lt_succAbove_iff]
        convert hinc (q.val - 2) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    have hσq := (hsig' (q.val - 1) (by omega)).mp hπq
    rw [hσ_mid (q.val - 1) (by omega),
      show (⟨q.val - 1 + 1, by omega⟩ : Fin (m + 1)) = q from Fin.ext (by dsimp; omega)] at hσq
    exact (succAbove_lt_iff_lt b _).mp hσq
  have hmono : ∀ {i k : ℕ}, p.val ≤ i → (hik : i ≤ k) → (hk : k < q.val) →
      (ρ ⟨i, by omega⟩).val + (k - i) ≤ (ρ ⟨k, by omega⟩).val := by
    intro i k hpi hik
    induction k, hik using Nat.le_induction with
    | base => intro _; simp
    | succ k hik ih =>
      intro hk; have h1 := ih (by omega)
      have h2 : (ρ ⟨k, by omega⟩).val < (ρ ⟨k + 1, by omega⟩).val := hinc k (by omega) hk
      omega
  have hdir' : a.val ≤ (ρ ⟨p.val, by omega⟩).val := hdir
  have hgap : a.val + (q.val - p.val) ≤ b.val := by
    have := hmono le_rfl (by omega : p.val ≤ q.val - 1) (by omega); omega
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hba : b.val = a.val + (q.val - p.val) := by omega
  have hρ_exact : ∀ k : ℕ, p.val ≤ k → (hk : k < q.val) →
      (ρ ⟨k, by omega⟩).val = a.val + (k - p.val) := fun k hpk hk ↦ by
    have h1 := hmono le_rfl hpk hk
    have h2 := hmono hpk (by omega : k ≤ q.val - 1) (by omega)
    omega
  have hρ_out : ∀ i : Fin m, (i.val < p.val ∨ q.val ≤ i.val) →
      (ρ i).val < a.val ∨ b.val ≤ (ρ i).val := by
    intro i hi; by_contra h; push Not at h
    let k := p.val + ((ρ i).val - a.val)
    have hρeq : ρ ⟨k, by omega⟩ = ρ i := Fin.ext (by rw [hρ_exact k (by omega) (by omega)]; omega)
    have hidx := congrArg Fin.val (ρ.injective hρeq); dsimp [k] at hidx; omega
  have hout : ∀ (x : Fin (m + 1)) (i : Fin m),
      p.succAbove i = x → q.succAbove i = x → (i.val < p.val ∨ q.val ≤ i.val) →
      (π x).val = (σ x).val := fun x i hp1 hq1 hi ↦ by
    rw [(congrArg π hp1.symm).trans (hπ i).symm, (congrArg σ hq1.symm).trans (hσ i).symm]
    rcases hρ_out i hi with hr | hr
    · rw [val_succAbove_of_lt hr, val_succAbove_of_lt (by omega)]
    · rw [val_succAbove_of_ge (by omega), val_succAbove_of_ge hr]
  ext x
  rcases lt_trichotomy x.val p.val with hxp | hxp | hxp
  · exact hout x ⟨x.val, by omega⟩ (Fin.ext (val_succAbove_of_lt (by dsimp; omega)))
      (Fin.ext (val_succAbove_of_lt (by dsimp; omega))) (Or.inl hxp)
  · have hσp : σ p = b.succAbove (ρ ⟨p.val, by omega⟩) := by
      simpa [show (⟨p.val, by omega⟩ : Fin (m + 1)) = p from Fin.ext rfl] using hσ_mid p.val hp_lt_q
    rw [Fin.ext hxp, show π p = a from rfl, hσp]
    have hr := hρ_exact p.val le_rfl hp_lt_q
    rw [val_succAbove_of_lt (by omega), hr]; omega
  · rcases lt_trichotomy x.val q.val with hxq | hxq | hxq
    · have hπx : π x = a.succAbove (ρ ⟨x.val - 1, by omega⟩) := by
        convert hπ_mid (x.val - 1) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
      have hσx : σ x = b.succAbove (ρ ⟨x.val, by omega⟩) := by
        simpa [Fin.eta] using hσ_mid x.val hxq
      have hr1 := hρ_exact (x.val - 1) (by omega) (by omega)
      have hr2 := hρ_exact x.val (by omega) hxq
      rw [hπx, hσx, val_succAbove_of_ge (by omega), val_succAbove_of_lt (by omega), hr1, hr2]; omega
    · have hπq : π q = a.succAbove (ρ ⟨q.val - 1, by omega⟩) := by
        convert hπ_mid (q.val - 1) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
      have hr := hρ_exact (q.val - 1) (by omega) (by omega)
      rw [Fin.ext hxq, show σ q = b from rfl, hπq, val_succAbove_of_ge (by omega), hr]; omega
    · exact hout x ⟨x.val - 1, by omega⟩
        (Fin.ext (by rw [val_succAbove_of_ge (by dsimp; omega)]; dsimp; omega))
        (Fin.ext (by rw [val_succAbove_of_ge (by dsimp; omega)]; dsimp; omega))
        (Or.inr (by dsimp; omega))

private lemma delOne_eq_imp_dist_le_and_eq_of_lt {m : ℕ} {π σ : Equiv.Perm (Fin (m + 1))}
    {p q : Fin (m + 1)} (hpq : p < q) (hdel : delOne π p = delOne σ q)
    (hsig : permSignature π = permSignature σ) :
    q.val - p.val ≤ Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) ∧
      (q.val - p.val = Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) → π = σ) := by
  have hp_lt_q : p.val < q.val := hpq
  by_cases hdir : (π p).val ≤ (delOne π p ⟨p.val, by omega⟩).val
  · exact delOne_eq_imp_dist_le_and_eq_of_lt_inc hpq hdel hsig hdir
  · let rev : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
    have hdel' : delOne (rev * π) p = delOne (rev * σ) q := by
      rw [delOne_revPerm_mul, delOne_revPerm_mul, hdel]
    have hdir' : ((rev * π) p).val ≤ (delOne (rev * π) p ⟨p.val, by omega⟩).val := by
      rw [delOne_revPerm_mul]
      simp only [rev, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega
    have hrev := delOne_eq_imp_dist_le_and_eq_of_lt_inc hpq hdel'
      (permSignature_revPerm_mul_eq hsig) hdir'
    rw [show Int.natAbs ((((rev * π) p).val : ℤ) - (((rev * σ) q).val : ℤ)) =
      Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) by
        simp only [rev, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega] at hrev
    exact ⟨hrev.1, fun heq ↦ mul_left_cancel (hrev.2 heq)⟩

private lemma delOne_eq_imp_dist_le_and_eq {m : ℕ} {π σ : Equiv.Perm (Fin (m + 1))}
    {p q : Fin (m + 1)} (hdel : delOne π p = delOne σ q)
    (hsig : permSignature π = permSignature σ) :
    Int.natAbs ((p.val : ℤ) - (q.val : ℤ)) ≤ Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) ∧
      (Int.natAbs ((p.val : ℤ) - (q.val : ℤ)) =
        Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) → π = σ) := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have h := delOne_eq_imp_dist_le_and_eq_of_lt hpq hdel hsig
    rw [show Int.natAbs ((p.val : ℤ) - (q.val : ℤ)) = q.val - p.val by
      have : p.val < q.val := hpq; omega]; exact h
  · refine ⟨by simp, fun heq ↦ ?_⟩
    have hab : π p = σ p := Fin.ext (by simp at heq; omega)
    ext x; by_cases hxp : x = p
    · rw [hxp, hab]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      rw [← succAbove_delOne π p i, ← succAbove_delOne σ p i, hab, hdel]
  · have h := delOne_eq_imp_dist_le_and_eq_of_lt hqp hdel.symm hsig.symm
    rw [show Int.natAbs ((p.val : ℤ) - (q.val : ℤ)) = p.val - q.val by
        have : q.val < p.val := hqp; omega,
      show Int.natAbs (((π p).val : ℤ) - ((σ q).val : ℤ)) =
        Int.natAbs (((σ q).val : ℤ) - ((π p).val : ℤ)) by omega]
    exact ⟨h.1, fun heq ↦ (h.2 heq).symm⟩

/-- **Single-PID Uniqueness** (`lem:single-pid-partition`): if two permutations share the same
single-PID syndrome $\nu_n(\pi) = \nu_n(\sigma)$ and a common 1-PID descendant, then
$\pi = \sigma$. -/
theorem singlePIDSyndrome_eq_of_common_one_pid {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    {ρ : Equiv.Perm (Fin (n - 1))}
    (hsyn : singlePIDSyndrome n π = singlePIDSyndrome n σ)
    (hπ : ρ ∈ pidDescendantsExact 1 π) (hσ : ρ ∈ pidDescendantsExact 1 σ) :
    π = σ := by
  cases n with
  | zero => exact Subsingleton.elim π σ
  | succ m =>
    cases m with
    | zero => ext x; have := (π x).isLt; have := (σ x).isLt; omega
    | succ k =>
      obtain ⟨p, hp⟩ := (mem_pidDescendantsExact_one_iff π ρ).mp hπ
      obtain ⟨q, hq⟩ := (mem_pidDescendantsExact_one_iff σ ρ).mp hσ
      have hdel : delOne π p = delOne σ q := hp.trans hq.symm
      obtain ⟨d₁, hd₁⟩ := exists_deleteAt_permSignature_delOne π p
      obtain ⟨d₂, hd₂⟩ := exists_deleteAt_permSignature_delOne σ q
      have hsig : permSignature π = permSignature σ :=
        TauCeti.vtCode_single_deletion_unique (n := k + 1)
          (a := vtSyndromeMod (k + 2) (permSignature π)) rfl (congrArg Prod.fst hsyn).symm
          (hd₁.symm.trans (by rw [hdel, hd₂]))
      have hdel_inv : delOne π⁻¹ (π p) = delOne σ⁻¹ (σ q) := by
        rw [← delOne_inv, ← delOne_inv, hdel]
      obtain ⟨e₁, he₁⟩ := exists_deleteAt_permSignature_delOne π⁻¹ (π p)
      obtain ⟨e₂, he₂⟩ := exists_deleteAt_permSignature_delOne σ⁻¹ (σ q)
      have hsig_inv : permSignature π⁻¹ = permSignature σ⁻¹ :=
        TauCeti.vtCode_single_deletion_unique (n := k + 1)
          (a := vtSyndromeMod (k + 2) (permSignature π⁻¹)) rfl (congrArg Prod.snd hsyn).symm
          (he₁.symm.trans (by rw [hdel_inv, he₂]))
      have hfwd := delOne_eq_imp_dist_le_and_eq hdel hsig
      have hbwd := delOne_eq_imp_dist_le_and_eq hdel_inv hsig_inv
      have hp_inv : π⁻¹ (π p) = p := π.symm_apply_apply p
      have hq_inv : σ⁻¹ (σ q) = q := σ.symm_apply_apply q
      rw [hp_inv, hq_inv] at hbwd
      exact hfwd.2 (le_antisymm hfwd.1 hbwd.1)

/-- **Single-PID Partition** (`lem:single-pid-partition`): every syndrome class
$\nu_n^{-1}(v) \subseteq \mathcal{S}_n$ corrects a single PID. -/
theorem singlePIDSyndrome_fiber_isPIDCode_one (n : ℕ) (v : ZMod n × ZMod n) :
    IsPIDCode 1 (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ singlePIDSyndrome n π = v) := by
  cases n with
  | zero => intro π _ σ _ hne; exact absurd (Subsingleton.elim π σ) hne
  | succ m =>
    rw [isPIDCode_iff_isIndepSet (Nat.succ_pos m)]
    intro π hπ σ hσ hne hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ hσ
    obtain ⟨ρ, hρπ, hρσ⟩ := Finset.not_disjoint_iff.mp hadj.2
    exact hne (singlePIDSyndrome_eq_of_common_one_pid (hπ.trans hσ.symm) hρπ hρσ)

/-- At most one permutation in a fixed $\nu_n$-syndrome class admits a given 1-PID descendant
(`lem:single-pid-partition`). -/
theorem card_singlePID_parents_in_fiber_le_one (n : ℕ) (ρ : Equiv.Perm (Fin (n - 1)))
    (v : ZMod n × ZMod n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      ρ ∈ pidDescendantsExact 1 π ∧ singlePIDSyndrome n π = v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro π₁ h₁ π₂ h₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact singlePIDSyndrome_eq_of_common_one_pid (h₁.2.trans h₂.2.symm) h₁.1 h₂.1

/-! ### 3. Residual Graph, Parent List, and Degree Bounds
(`lem:residual-parent-list`, `cor:residual-degree`) -/

/-- Residual confusability graph $G_{n,t}(v)$ induced by `pidConfusabilityGraph n t` on the
$\nu_n$-syndrome fiber $\{ \pi \in \mathcal{S}_n \mid \nu_n(\pi) = v \}$. -/
def pidResidualGraph (n t : ℕ) (v : ZMod n × ZMod n) :
    SimpleGraph { π : Equiv.Perm (Fin n) // singlePIDSyndrome n π = v } :=
  (pidConfusabilityGraph n t).comap Subtype.val

instance instDecidableRelPIDResidualGraph (n t : ℕ) (v : ZMod n × ZMod n) :
    DecidableRel (pidResidualGraph n t v).Adj := fun x y ↦ by
  unfold pidResidualGraph; infer_instance

@[simp]
lemma pidResidualGraph_adj {n t : ℕ} {v : ZMod n × ZMod n}
    (x y : { π : Equiv.Perm (Fin n) // singlePIDSyndrome n π = v }) :
    (pidResidualGraph n t v).Adj x y ↔ (pidConfusabilityGraph n t).Adj x.1 y.1 := Iff.rfl

/-- Residual parent-list bound $L_{n,t} = \binom{n-1}{t-1}^2 (t-1)!$ (`eq:Lnt`). -/
def residualParentBound (n t : ℕ) : ℕ :=
  ((n - 1).choose (t - 1)) ^ 2 * (t - 1).factorial

private lemma mem_pidDescendantsExact_permCongr {m₁ m₂ s : ℕ} (hm : m₁ = m₂)
    {π : Equiv.Perm (Fin m₁)} {τ : Equiv.Perm (Fin (m₁ - s))}
    (hτ : τ ∈ pidDescendantsExact s π) :
    (finCongr (congrArg (· - s) hm)).permCongr τ ∈
      pidDescendantsExact s ((finCongr hm).permCongr π) := by
  subst hm
  have hr1 : (finCongr (rfl : m₁ = m₁)).permCongr π = π := by ext i; rfl
  have hr2 : (finCongr (rfl : m₁ - s = m₁ - s)).permCongr τ = τ := by ext i; rfl
  rwa [hr1, hr2]

private lemma exists_intermediate_one_pid {n t : ℕ} (ht : 1 ≤ t) (hn : t ≤ n)
    {π : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin (n - t))}
    (hτ : τ ∈ pidDescendantsExact t π) :
    ∃ ρ : Equiv.Perm (Fin (n - 1)),
      ρ ∈ pidDescendantsExact 1 π ∧
      (finCongr (by omega : n - t = (n - 1) - (t - 1))).permCongr τ ∈
        pidDescendantsExact (t - 1) ρ := by
  obtain ⟨I, hI, rfl⟩ := mem_pidDescendantsExact_iff.mp hτ
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have h1 : ({p} : Finset (Fin n)).card = 1 := Finset.card_singleton p
  let ρ : Equiv.Perm (Fin (n - 1)) := (finCongr (congrArg (n - ·) h1)).permCongr (delPID {p} π)
  refine ⟨ρ, mem_pidDescendantsExact_iff.mpr ⟨{p}, h1, rfl⟩, ?_⟩
  have hpc : ({p}ᶜ : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, h1]
  let emb : Fin (n - 1) ↪o Fin n := ({p}ᶜ : Finset (Fin n)).orderEmbOfFin hpc
  let K : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ emb i ∈ I
  have hKimg : K.image emb = I.erase p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, K]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.notMem_singleton.mp (Finset.mem_compl.mp
        (Finset.orderEmbOfFin_mem ({p}ᶜ : Finset (Fin n)) hpc i)), hi⟩
    · rintro ⟨hne, hxI⟩
      have hxpc : x ∈ ({p}ᶜ : Finset (Fin n)) := by simp [hne]
      let i := (({p}ᶜ : Finset (Fin n)).orderIsoOfFin hpc).symm ⟨x, hxpc⟩
      have hval : emb i = x := congrArg Subtype.val
        ((({p}ᶜ : Finset (Fin n)).orderIsoOfFin hpc).apply_symm_apply ⟨x, hxpc⟩)
      exact ⟨i, hval.symm ▸ hxI, hval⟩
  have hK : K.card = t - 1 := by
    rw [← Finset.card_image_of_injective K emb.injective, hKimg, Finset.card_erase_of_mem hp, hI]
  rw [mem_pidDescendantsExact_iff]
  refine ⟨K, hK, ?_⟩
  have hKc : Kᶜ.card = (n - 1) - (t - 1) := by rw [Finset.card_compl, Fintype.card_fin, hK]
  have hIc : Iᶜ.card = n - t := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hIc2 : Iᶜ.card = (n - 1) - (t - 1) := by omega
  have hcomp_ord : (Kᶜ.orderEmbOfFin hKc).trans emb = Iᶜ.orderEmbOfFin hIc2 :=
    Finset.orderEmbOfFin_unique' hIc2 fun i ↦ by
      have hi := Finset.orderEmbOfFin_mem Kᶜ hKc i
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, K] at hi ⊢
      exact hi
  have hinj : Function.Injective (fun k : Fin ((n - 1) - (t - 1)) ↦ π (Iᶜ.orderEmbOfFin hIc2 k)) :=
    π.injective.comp (Iᶜ.orderEmbOfFin hIc2).injective
  have hlt1 : ∀ a b : Fin ((n - 1) - (t - 1)),
      (finCongr (congrArg ((n - 1) - ·) hK)).permCongr (delPID K ρ) a <
        (finCongr (congrArg ((n - 1) - ·) hK)).permCongr (delPID K ρ) b ↔
      π (Iᶜ.orderEmbOfFin hIc2 a) < π (Iᶜ.orderEmbOfFin hIc2 b) := fun a b ↦ by
    rw [delPID_lt_iff ρ K hK hKc a b, delPID_lt_iff π {p} h1 hpc _ _, ← hcomp_ord]; rfl
  have hlt2 : ∀ a b : Fin ((n - 1) - (t - 1)),
      (finCongr (by omega : n - t = (n - 1) - (t - 1))).permCongr
          ((finCongr (congrArg (n - ·) hI)).permCongr (delPID I π)) a <
        (finCongr (by omega : n - t = (n - 1) - (t - 1))).permCongr
          ((finCongr (congrArg (n - ·) hI)).permCongr (delPID I π)) b ↔
      π (Iᶜ.orderEmbOfFin hIc2 a) < π (Iᶜ.orderEmbOfFin hIc2 b) := fun a b ↦ by
    change (finCongr (congrArg (n - ·) hI)).permCongr (delPID I π) ((finCongr _).symm a) <
      (finCongr (congrArg (n - ·) hI)).permCongr (delPID I π) ((finCongr _).symm b) ↔ _
    rw [delPID_lt_iff π I hI hIc _ _,
      orderEmbOfFin_cast Iᶜ hIc hIc2 ((finCongr (by omega : n - t = (n - 1) - (t - 1))).symm a) a
        rfl,
      orderEmbOfFin_cast Iᶜ hIc hIc2 ((finCongr (by omega : n - t = (n - 1) - (t - 1))).symm b) b
        rfl]
  exact (eq_std_of_lt_iff hinj hlt1).trans (eq_std_of_lt_iff hinj hlt2).symm

/-- **Residual Parent List** (`lem:residual-parent-list`): for $1 \le t \le n$, every
$\tau \in \mathcal{S}_{n-t}$ has at most $L_{n,t} = \binom{n-1}{t-1}^2 (t-1)!$ exact-$t$ PID
parents in any $\nu_n$-syndrome class. -/
theorem card_residual_pidParents_le {n t : ℕ} (ht : 1 ≤ t) (hn : t ≤ n)
    (τ : Equiv.Perm (Fin (n - t))) (v : ZMod n × ZMod n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      τ ∈ pidDescendantsExact t π ∧ singlePIDSyndrome n π = v).card ≤
      residualParentBound n t := by
  have hsum : (n - t) + (t - 1) = n - 1 := by omega
  let R : Finset (Equiv.Perm (Fin (n - 1))) :=
    (pidParents (n - t) (t - 1) τ).image fun ρ ↦ (finCongr hsum).permCongr ρ
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        τ ∈ pidDescendantsExact t π ∧ singlePIDSyndrome n π = v) ⊆
      R.biUnion fun ρ ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ρ ∈ pidDescendantsExact 1 π ∧ singlePIDSyndrome n π = v := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_intermediate_one_pid ht hn hπ.1
    refine Finset.mem_biUnion.mpr ⟨ρ, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ1, hπ.2⟩⟩
    refine Finset.mem_image.mpr ⟨(finCongr hsum.symm).permCongr ρ, ?_, by ext i; simp⟩
    change (finCongr hsum.symm).permCongr ρ ∈ Finset.univ.filter _
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    convert mem_pidDescendantsExact_permCongr hsum.symm hρ2 using 1; ext i; rfl
  calc _ ≤ (R.biUnion fun ρ ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ρ ∈ pidDescendantsExact 1 π ∧ singlePIDSyndrome n π = v).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ ρ ∈ R, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ρ ∈ pidDescendantsExact 1 π ∧ singlePIDSyndrome n π = v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ρ ∈ R, 1 := Finset.sum_le_sum fun ρ _ ↦ card_singlePID_parents_in_fiber_le_one n ρ v
    _ = R.card := by simp
    _ ≤ (pidParents (n - t) (t - 1) τ).card := Finset.card_image_le
    _ ≤ (t - 1).factorial * (((n - t) + (t - 1)).choose (t - 1)) ^ 2 :=
          card_pidParents_le (n - t) (t - 1) τ
    _ = residualParentBound n t := by rw [hsum, residualParentBound, mul_comm]

/-- Residual degree bound $K_{n,t} = \binom{n}{t} L_{n,t}$ (`eq:Knt`). -/
def residualDegreeBound (n t : ℕ) : ℕ :=
  n.choose t * residualParentBound n t

/-- Upper bound $K_{n,t} \le (t-1)! n^{3t-2}$ for $t \ge 1$ (`eq:Knt`). -/
theorem residualDegreeBound_le {n t : ℕ} (ht : 1 ≤ t) :
    residualDegreeBound n t ≤ (t - 1).factorial * n ^ (3 * t - 2) := by
  have hch : ∀ a b : ℕ, a.choose b ≤ a ^ b := fun a b ↦ calc
    a.choose b ≤ b.factorial * a.choose b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ = a.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b
  have hc2 : (n - 1).choose (t - 1) ≤ n ^ (t - 1) :=
    (hch (n - 1) (t - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) (t - 1))
  have hexp : t + 2 * (t - 1) = 3 * t - 2 := by omega
  calc residualDegreeBound n t
      = n.choose t * (((n - 1).choose (t - 1)) ^ 2 * (t - 1).factorial) := rfl
    _ ≤ n ^ t * ((n ^ (t - 1)) ^ 2 * (t - 1).factorial) := by have := hch n t; gcongr
    _ = (t - 1).factorial * n ^ (t + 2 * (t - 1)) := by
          rw [← pow_mul, mul_comm (t - 1) 2, pow_add]; ring
    _ = (t - 1).factorial * n ^ (3 * t - 2) := by rw [hexp]

/-- **Residual Degree Bound** (`cor:residual-degree`): every vertex of $G_{n,t}(v)$ has degree at
most $K_{n,t}$ for $1 \le t \le n$. -/
theorem pidResidualGraph_degree_le {n t : ℕ} (ht : 1 ≤ t) (hn : t ≤ n) (v : ZMod n × ZMod n)
    (x : { π : Equiv.Perm (Fin n) // singlePIDSyndrome n π = v }) :
    (pidResidualGraph n t v).degree x ≤ residualDegreeBound n t := by
  rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub : ((pidResidualGraph n t v).neighborFinset x).image Subtype.val ⊆
      (pidDescendantsExact t x.1).biUnion fun τ ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          τ ∈ pidDescendantsExact t π ∧ singlePIDSyndrome n π = v := by
    intro π hπ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hπ
    rw [SimpleGraph.mem_neighborFinset, pidResidualGraph_adj] at hy
    obtain ⟨τ, hτx, hτy⟩ := Finset.not_disjoint_iff.mp hy.2
    exact Finset.mem_biUnion.mpr ⟨τ, hτx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτy, y.2⟩⟩
  calc _ ≤ ((pidDescendantsExact t x.1).biUnion fun τ ↦ Finset.univ.filter fun π ↦
              τ ∈ pidDescendantsExact t π ∧ singlePIDSyndrome n π = v).card :=
            Finset.card_le_card hsub
    _ ≤ ∑ τ ∈ pidDescendantsExact t x.1, (Finset.univ.filter fun π ↦
            τ ∈ pidDescendantsExact t π ∧ singlePIDSyndrome n π = v).card := Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ pidDescendantsExact t x.1, residualParentBound n t :=
          Finset.sum_le_sum fun τ _ ↦ card_residual_pidParents_le ht hn τ v
    _ = (pidDescendantsExact t x.1).card * residualParentBound n t := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n.choose t * residualParentBound n t :=
          Nat.mul_le_mul_right _ (card_pidDescendantsExact_le t x.1)

/-! ### 4. Local Algebraic Fingerprint (`lem:local-fingerprint`) and Two-Stage Compression -/

/-- Base-$q$ expansion polynomial $P_u(X) = \sum_{i=0}^{\ell-1} c_i(u) X^i \in \mathbb{Z}_q[X]$
of a natural number $u$. -/
noncomputable def baseQPoly (q ℓ : ℕ) (u : ℕ) : Polynomial (ZMod q) :=
  ∑ i ∈ Finset.range ℓ, Polynomial.C (((u / q ^ i) % q : ℕ) : ZMod q) * Polynomial.X ^ i

/-- Computable evaluation of `baseQPoly q ℓ u` at `a : ZMod q`. -/
def baseQEval (q ℓ u : ℕ) (a : ZMod q) : ZMod q :=
  ∑ i ∈ Finset.range ℓ, (((u / q ^ i) % q : ℕ) : ZMod q) * a ^ i

lemma eval_baseQPoly (q ℓ u : ℕ) (a : ZMod q) :
    (baseQPoly q ℓ u).eval a = baseQEval q ℓ u a := by
  induction ℓ with
  | zero => simp [baseQPoly, baseQEval]
  | succ ℓ ih =>
    simp only [baseQPoly, baseQEval, Finset.sum_range_succ, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at ih ⊢
    rw [ih]

lemma coeff_baseQPoly (q ℓ u k : ℕ) :
    (baseQPoly q ℓ u).coeff k = if k < ℓ then (((u / q ^ k) % q : ℕ) : ZMod q) else 0 := by
  induction ℓ with
  | zero => simp [baseQPoly]
  | succ ℓ ih =>
    simp only [baseQPoly, Finset.sum_range_succ, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow] at ih ⊢
    rw [ih]
    by_cases hk : k = ℓ
    · subst hk; simp
    · by_cases hlt : k < ℓ
      · simp [hk, hlt, show k < ℓ + 1 by omega]
      · simp [hk, hlt, show ¬ (k < ℓ + 1) by omega]

/-- The degree of `baseQPoly q ℓ u` is at most $\ell - 1$. -/
theorem natDegree_baseQPoly_le (q ℓ u : ℕ) : (baseQPoly q ℓ u).natDegree ≤ ℓ - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_baseQPoly]; simp [show ¬ (k < ℓ) by omega]

/-- Base-$q$ polynomial encoding is injective on $\{0, \ldots, q^\ell - 1\}$ for $q \ge 2$. -/
theorem baseQPoly_injOn {q ℓ u v : ℕ} (hq : 2 ≤ q) (hu : u < q ^ ℓ) (hv : v < q ^ ℓ)
    (heq : baseQPoly q ℓ u = baseQPoly q ℓ v) : u = v := by
  have : NeZero q := ⟨by omega⟩
  induction ℓ generalizing u v with
  | zero => simp only [pow_zero] at hu hv; omega
  | succ ℓ ih =>
    have h0 := congrArg (fun p : Polynomial (ZMod q) ↦ p.coeff 0) heq
    simp only [coeff_baseQPoly, Nat.zero_lt_succ, ↓reduceIte, pow_zero, Nat.div_one] at h0
    have hmod : u % q = v % q := by
      have h1 := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt u (by omega)),
        ZMod.val_natCast_of_lt (Nat.mod_lt v (by omega))] at h1
    have hdiv_poly : baseQPoly q ℓ (u / q) = baseQPoly q ℓ (v / q) := by
      ext k; rw [coeff_baseQPoly, coeff_baseQPoly]
      split_ifs with hk
      · have hstep := congrArg (fun p : Polynomial (ZMod q) ↦ p.coeff (k + 1)) heq
        simp only [coeff_baseQPoly, Nat.add_lt_add_iff_right, hk, ↓reduceIte] at hstep
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using hstep
      · rfl
    have hdiv := ih (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ]))
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])) hdiv_poly
    rw [← Nat.div_add_mod u q, ← Nat.div_add_mod v q, hdiv, hmod]

/-- Minimal evaluation point $a(x) \in \mathbb{F}_q$ separating $P_x$ from all neighbor
polynomials $P_y$ ($y \in N_G(x)$) under the standard representative ordering on `Fin q`. -/
def localFingerprintPoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : ℕ} (c : V → Fin U) (q ℓ : ℕ) (x : V) :
    ZMod q :=
  let good : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦
    ∀ y ∈ G.neighborFinset x,
      baseQEval q ℓ (c x).val (a.val : ZMod q) ≠ baseQEval q ℓ (c y).val (a.val : ZMod q)
  if h : good.Nonempty then ((good.min' h).val : ZMod q) else 0

/-- Local algebraic fingerprint color $\Phi_c(x) = (a(x), P_x(a(x))) \in \mathbb{F}_q^2$
(`lem:local-fingerprint`). -/
def localFingerprintColor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : ℕ} (c : V → Fin U) (q ℓ : ℕ) (x : V) :
    ZMod q × ZMod q :=
  let a := localFingerprintPoint G c q ℓ x
  (a, baseQEval q ℓ (c x).val a)

lemma localFingerprintPoint_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U q ℓ K : ℕ} [Fact q.Prime]
    {c : V → Fin U} (hU : U ≤ q ^ ℓ) (hdeg : ∀ x : V, G.degree x ≤ K)
    (hqK : K * (ℓ - 1) < q) (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) (x : V) :
    ∀ y ∈ G.neighborFinset x,
      (baseQPoly q ℓ (c x).val).eval (localFingerprintPoint G c q ℓ x) ≠
        (baseQPoly q ℓ (c y).val).eval (localFingerprintPoint G c q ℓ x) := by
  have hprime : q.Prime := Fact.out
  let good : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦
    ∀ y ∈ G.neighborFinset x,
      baseQEval q ℓ (c x).val (a.val : ZMod q) ≠ baseQEval q ℓ (c y).val (a.val : ZMod q)
  have hgood_ne : good.Nonempty := by
    let bad : Finset (ZMod q) := (G.neighborFinset x).biUnion fun y ↦
      ((baseQPoly q ℓ (c x).val - baseQPoly q ℓ (c y).val).roots).toFinset
    have hbad_card : bad.card < q := calc
      bad.card ≤ ∑ y ∈ G.neighborFinset x,
            ((baseQPoly q ℓ (c x).val - baseQPoly q ℓ (c y).val).roots).toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset x, (ℓ - 1) := Finset.sum_le_sum fun y _ ↦
            (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans <|
              (Polynomial.natDegree_sub_le _ _).trans <|
                max_le (natDegree_baseQPoly_le q ℓ _) (natDegree_baseQPoly_le q ℓ _)
      _ = G.degree x * (ℓ - 1) := by rw [Finset.sum_const, smul_eq_mul, SimpleGraph.degree]
      _ ≤ K * (ℓ - 1) := Nat.mul_le_mul_right _ (hdeg x)
      _ < q := hqK
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa [ZMod.card] using hbad_card : bad.card < (Finset.univ : Finset (ZMod q)).card)
    refine ⟨⟨a₀.val, ZMod.val_lt a₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hev ↦ ?_⟩⟩
    rw [ZMod.natCast_zmod_val, ← eval_baseQPoly, ← eval_baseQPoly] at hev
    have hne_poly : baseQPoly q ℓ (c x).val - baseQPoly q ℓ (c y).val ≠ 0 := fun hzero ↦
      hc x y ((SimpleGraph.mem_neighborFinset G x y).mp hy) (Fin.ext (baseQPoly_injOn hprime.two_le
        (lt_of_lt_of_le (c x).isLt hU) (lt_of_lt_of_le (c y).isLt hU) (sub_eq_zero.mp hzero)))
    have hroot : a₀ ∈ (baseQPoly q ℓ (c x).val - baseQPoly q ℓ (c y).val).roots := by
      rw [Polynomial.mem_roots hne_poly, Polynomial.IsRoot.def, Polynomial.eval_sub, hev, sub_self]
    exact ha₀ (Finset.mem_biUnion.mpr ⟨y, hy, Multiset.mem_toFinset.mpr hroot⟩)
  intro y hy
  rw [eval_baseQPoly, eval_baseQPoly]
  have hpt : localFingerprintPoint G c q ℓ x = ((good.min' hgood_ne).val : ZMod q) := by
    change (if h : good.Nonempty then ((good.min' h).val : ZMod q) else 0) = _
    simp only [hgood_ne, ↓reduceDIte]
  rw [hpt]
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood_ne)).2 y hy

/-- **Local Algebraic Fingerprint** (`lem:local-fingerprint`): if $c : V \to \mathrm{Fin}\,U$ is a
proper coloring of $G$ with maximum degree $\le K$, $q$ is prime, $U \le q^\ell$, and
$K(\ell - 1) < q$, then $\Phi_c : V \to \mathbb{F}_q^2$ is a proper coloring of $G$. -/
theorem localFingerprintColor_proper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U q ℓ K : ℕ} [Fact q.Prime]
    {c : V → Fin U} (hU : U ≤ q ^ ℓ) (hdeg : ∀ x : V, G.degree x ≤ K)
    (hqK : K * (ℓ - 1) < q) (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) :
    ∀ x y : V, G.Adj x y → localFingerprintColor G c q ℓ x ≠ localFingerprintColor G c q ℓ y := by
  intro x y hadj heq
  have ha : localFingerprintPoint G c q ℓ x = localFingerprintPoint G c q ℓ y :=
    congrArg Prod.fst heq
  have hval : baseQEval q ℓ (c x).val (localFingerprintPoint G c q ℓ x) =
      baseQEval q ℓ (c y).val (localFingerprintPoint G c q ℓ y) := congrArg Prod.snd heq
  rw [← ha, ← eval_baseQPoly, ← eval_baseQPoly] at hval
  exact localFingerprintPoint_spec G hU hdeg hqK hc x y
    ((SimpleGraph.mem_neighborFinset G x y).mpr hadj) hval

/-- `SimpleGraph.Coloring` wrapper for `localFingerprintColor` (`lem:local-fingerprint`). -/
def localFingerprintColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U q ℓ K : ℕ} [Fact q.Prime]
    {c : V → Fin U} (hU : U ≤ q ^ ℓ) (hdeg : ∀ x : V, G.degree x ≤ K)
    (hqK : K * (ℓ - 1) < q) (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) :
    G.Coloring (ZMod q × ZMod q) :=
  SimpleGraph.Coloring.mk (localFingerprintColor G c q ℓ)
    (fun {x y} hadj ↦ localFingerprintColor_proper G hU hdeg hqK hc x y hadj)

/-- The smallest prime strictly greater than `m`. -/
def nextPrimeGt (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (m + 1))

/-- `nextPrimeGt m` is prime. -/
theorem nextPrimeGt_prime (m : ℕ) : (nextPrimeGt m).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (m + 1))).2

/-- `nextPrimeGt m` is strictly greater than `m`. -/
theorem lt_nextPrimeGt (m : ℕ) : m < nextPrimeGt m :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (m + 1))).1

/-- Minimality of `nextPrimeGt m` among primes strictly greater than `m`. -/
theorem nextPrimeGt_le_of_prime {m p : ℕ} (hm : m < p) (hp : p.Prime) : nextPrimeGt m ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (m + 1)) ⟨hm, hp⟩

/-- Bertrand bound: for $m \ge 2$, the smallest prime strictly greater than $m$ is strictly less
than $2m$. -/
theorem nextPrimeGt_lt_two_mul {m : ℕ} (hm : 2 ≤ m) : nextPrimeGt m < 2 * m := by
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hle : nextPrimeGt m ≤ p := nextPrimeGt_le_of_prime hmp hp
  have hne : p ≠ 2 * m := by
    rintro rfl; rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 m) with h2 | h2 <;> omega
  omega

/-- Stage-1 Bertrand prime $q_0$: the smallest prime strictly greater than $2 n K$. -/
def twoStageQ0 (n K : ℕ) : ℕ := nextPrimeGt (2 * n * K)

/-- Stage-2 Bertrand prime $q_1$: the smallest prime strictly greater than $4 K$. -/
def twoStageQ1 (K : ℕ) : ℕ := nextPrimeGt (4 * K)

/-- `twoStageQ0 n K` is prime. -/
theorem twoStageQ0_prime (n K : ℕ) : (twoStageQ0 n K).Prime := nextPrimeGt_prime (2 * n * K)

/-- `twoStageQ1 K` is prime. -/
theorem twoStageQ1_prime (K : ℕ) : (twoStageQ1 K).Prime := nextPrimeGt_prime (4 * K)

/-- Bertrand upper bound $q_0 < 4 n K$ for $n, K \ge 1$. -/
theorem twoStageQ0_lt {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) : twoStageQ0 n K < 4 * n * K := calc
  twoStageQ0 n K < 2 * (2 * n * K) := nextPrimeGt_lt_two_mul (by nlinarith)
  _ = 4 * n * K := by ring

/-- Bertrand upper bound $q_1 < 8 K$ for $K \ge 1$. -/
theorem twoStageQ1_lt {K : ℕ} (hK : 1 ≤ K) : twoStageQ1 K < 8 * K := calc
  twoStageQ1 K < 2 * (4 * K) := nextPrimeGt_lt_two_mul (by omega)
  _ = 8 * K := by ring

/-- Squared stage-2 palette bound $q_1^2 < 64 K^2$ for $K \ge 1$. -/
theorem twoStageQ1_sq_lt {K : ℕ} (hK : 1 ≤ K) : (twoStageQ1 K) ^ 2 < 64 * K ^ 2 := by
  have := twoStageQ1_lt hK; nlinarith

/-- Two-stage local algebraic fingerprint compression: compresses any proper coloring
`c0 : V → Fin U` (with `U ≤ n!`) on a graph `G` of maximum degree at most `K` (`1 ≤ n ≤ K`) into
`ZMod (twoStageQ1 K) × ZMod (twoStageQ1 K)`. -/
def twoStageFingerprintColor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : ℕ} (c0 : V → Fin U) (n K : ℕ) (x : V) :
    ZMod (twoStageQ1 K) × ZMod (twoStageQ1 K) :=
  let q0 := twoStageQ0 n K
  let q1 := twoStageQ1 K
  let c1 : V → ZMod q0 × ZMod q0 := localFingerprintColor G c0 q0 n
  let c1Fin : V → Fin (q0 ^ 2) := fun v ↦
    ⟨(c1 v).1.val * q0 + (c1 v).2.val, by
      have : NeZero q0 := ⟨(twoStageQ0_prime n K).ne_zero⟩
      have := ZMod.val_lt (c1 v).1; have := ZMod.val_lt (c1 v).2; nlinarith⟩
  localFingerprintColor G c1Fin q1 4 x

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- Properness of two-stage local algebraic fingerprint compression for any finite graph `G` with
maximum degree at most `K`, `1 ≤ n ≤ K`, and proper base coloring `c0 : V → Fin U` with
`U ≤ n!`. -/
theorem twoStageFingerprintColor_proper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : ℕ} {c0 : V → Fin U} {n K : ℕ}
    (hn : 1 ≤ n) (hK : n ≤ K) (hU : U ≤ n.factorial)
    (hdeg : ∀ x : V, G.degree x ≤ K) (hc0 : ∀ x y : V, G.Adj x y → c0 x ≠ c0 y) :
    ∀ x y : V, G.Adj x y →
      twoStageFingerprintColor G c0 n K x ≠ twoStageFingerprintColor G c0 n K y := by
  have hK1 : 1 ≤ K := le_trans hn hK
  let q0 := twoStageQ0 n K; let q1 := twoStageQ1 K
  have : Fact q0.Prime := ⟨twoStageQ0_prime n K⟩
  have : Fact q1.Prime := ⟨twoStageQ1_prime K⟩
  have hq0_gt : 2 * n * K < q0 := lt_nextPrimeGt (2 * n * K)
  have hq0_lt : q0 < 4 * n * K := twoStageQ0_lt hn hK1
  have hq1_gt : 4 * K < q1 := lt_nextPrimeGt (4 * K)
  have hU0 : U ≤ q0 ^ n :=
    hU.trans ((factorial_le_pow_self n).trans (Nat.pow_le_pow_left (by nlinarith) n))
  have hc1_proper := localFingerprintColor_proper G hU0 hdeg
    (by have := Nat.mul_le_mul_left K (Nat.sub_le n 1); nlinarith) hc0
  let c1Fin : V → Fin (q0 ^ 2) := fun v ↦
    ⟨(localFingerprintColor G c0 q0 n v).1.val * q0 + (localFingerprintColor G c0 q0 n v).2.val, by
      have := ZMod.val_lt (localFingerprintColor G c0 q0 n v).1
      have := ZMod.val_lt (localFingerprintColor G c0 q0 n v).2; nlinarith⟩
  have hc1Fin_proper : ∀ x y : V, G.Adj x y → c1Fin x ≠ c1Fin y := fun x y hadj heq ↦ by
    obtain ⟨h1, h2⟩ := nat_mul_add_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrArg Fin.val heq)
    exact hc1_proper x y hadj (Prod.ext (ZMod.val_injective q0 h1) (ZMod.val_injective q0 h2))
  have hU1 : q0 ^ 2 ≤ q1 ^ 4 := by
    have hq0_sq : q0 ^ 2 < (4 * n * K) ^ 2 := by nlinarith
    have hnk : n ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hK 2
    have hk4 : 16 * n ^ 2 * K ^ 2 ≤ 16 * K ^ 2 * K ^ 2 := by gcongr
    have h16 : (4 * n * K) ^ 2 ≤ (4 * K) ^ 4 := by
      have : (4 * n * K) ^ 2 = 16 * n ^ 2 * K ^ 2 := by ring
      have : (4 * K) ^ 4 = 256 * K ^ 4 := by ring
      nlinarith
    exact le_trans hq0_sq.le (h16.trans (Nat.pow_le_pow_left hq1_gt.le 4))
  exact localFingerprintColor_proper G hU1 hdeg (by omega) hc1Fin_proper

/-! ### 5. Inner PID Syndrome (`thm:inner-pid-syndrome`) -/

/-- Mixed-radix factorial sum of digits $c_i < n - i$ is strictly less than $n!$. -/
theorem factorialRadix_lt (n : ℕ) (c : Fin n → ℕ) (hc : ∀ i : Fin n, c i < n - i.val) :
    (∑ i : Fin n, c i * (n - 1 - i.val).factorial) < n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    have hsub : ∀ i : Fin m, m - (i.val + 1) = m - 1 - i.val := fun i ↦ by omega
    simp_rw [hsub]
    have htail := ih (fun i ↦ c i.succ) fun i ↦ by
      have := hc i.succ; simp only [Fin.val_succ] at this; omega
    have h0 : c 0 ≤ m := Nat.lt_succ_iff.mp (by simpa using hc 0)
    have hmul := Nat.mul_le_mul_right m.factorial (Nat.add_le_add_right h0 1)
    nlinarith

private lemma factorialRadix_injective (n : ℕ) {c₁ c₂ : Fin n → ℕ}
    (hc₁ : ∀ i : Fin n, c₁ i < n - i.val) (hc₂ : ∀ i : Fin n, c₂ i < n - i.val)
    (heq : ∑ i : Fin n, c₁ i * (n - 1 - i.val).factorial =
      ∑ i : Fin n, c₂ i * (n - 1 - i.val).factorial) : c₁ = c₂ := by
  induction n with
  | zero => exact funext fun i ↦ i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ] at heq
    have hsub : ∀ i : Fin m, m - (i.val + 1) = m - 1 - i.val := fun i ↦ by omega
    simp_rw [hsub] at heq
    have h1 : ∀ i : Fin m, c₁ i.succ < m - i.val := fun i ↦ by
      have := hc₁ i.succ; simp only [Fin.val_succ] at this; omega
    have h2 : ∀ i : Fin m, c₂ i.succ < m - i.val := fun i ↦ by
      have := hc₂ i.succ; simp only [Fin.val_succ] at this; omega
    obtain ⟨h0, htail_eq⟩ :=
      nat_mul_add_inj (factorialRadix_lt m _ h1) (factorialRadix_lt m _ h2) heq
    have hrest := ih h1 h2 htail_eq
    funext i; exact Fin.cases h0 (fun j ↦ congrFun hrest j) i

/-- Computable Lehmer rank of a permutation $\pi \in \mathcal{S}_n$ in $\{0, \ldots, n! - 1\}$,
defined via factorial-radix encoding of `Equiv.Perm.lehmerCode`. -/
def lehmerRank {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n.factorial :=
  ⟨∑ i : Fin n, π.lehmerCode i * (n - 1 - i.val).factorial,
    factorialRadix_lt n π.lehmerCode π.lehmerCode_lt⟩

/-- `lehmerRank` is injective on `Equiv.Perm (Fin n)`. -/
theorem lehmerRank_injective (n : ℕ) : Function.Injective (lehmerRank (n := n)) := fun _ _ h ↦
  Equiv.Perm.lehmerCode_injective
    (factorialRadix_injective n (Equiv.Perm.lehmerCode_lt _) (Equiv.Perm.lehmerCode_lt _)
      (congrArg Fin.val h))

/-- Bijection between `Equiv.Perm (Fin n)` and `Fin n.factorial` induced by `lehmerRank`. -/
noncomputable def lehmerRankEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Fin n.factorial :=
  Equiv.ofBijective (lehmerRank (n := n)) <| by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin]
    exact ⟨lehmerRank_injective n, rfl⟩

/-- Stage-1 prime $q_0$ for the inner PID syndrome: smallest prime strictly greater than
$2 n K_{n,t}$. -/
def pidQ0 (n t : ℕ) : ℕ := twoStageQ0 n (residualDegreeBound n t)

/-- Stage-2 prime $q_1$ for the inner PID syndrome: smallest prime strictly greater than
$4 K_{n,t}$. -/
def pidQ1 (n t : ℕ) : ℕ := twoStageQ1 (residualDegreeBound n t)

/-- `pidQ0 n t` is prime. -/
theorem pidQ0_prime (n t : ℕ) : (pidQ0 n t).Prime := twoStageQ0_prime n (residualDegreeBound n t)

/-- `pidQ1 n t` is prime. -/
theorem pidQ1_prime (n t : ℕ) : (pidQ1 n t).Prime := twoStageQ1_prime (residualDegreeBound n t)

instance instNeZeroPidQ1 (n t : ℕ) : NeZero (pidQ1 n t) := ⟨(pidQ1_prime n t).ne_zero⟩

/-- For $t \ge 1$ and $n \ge t + 1$, the residual degree bound satisfies $n \le K_{n,t}$. -/
theorem le_residualDegreeBound {n t : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    n ≤ residualDegreeBound n t := by
  have hch1 : t ≤ (n - 1).choose (t - 1) := by
    have h1 := Nat.choose_le_choose (t - 1) (show t ≤ n - 1 by omega)
    have h2 : t.choose (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t), show t - (t - 1) = 1 by omega,
        Nat.choose_one_right]
    omega
  have hnt : n ≤ n.choose t := by
    have hmul : n.choose t * t = n * (n - 1).choose (t - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m k).symm
    exact Nat.le_of_mul_le_mul_right (hmul ▸ Nat.mul_le_mul_left n hch1) (by omega)
  have hL : 1 ≤ residualParentBound n t :=
    Nat.mul_pos (by nlinarith : 0 < ((n - 1).choose (t - 1)) ^ 2) (Nat.factorial_pos (t - 1))
  exact le_trans hnt (Nat.le_mul_of_pos_right _ hL)

/-- Bertrand upper bound $q_0 < 4 n K_{n,t}$ for $t \ge 1$ and $n \ge t + 1$. -/
theorem pidQ0_lt {n t : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    pidQ0 n t < 4 * n * residualDegreeBound n t :=
  twoStageQ0_lt (by omega) (le_trans (by omega) (le_residualDegreeBound ht hn))

/-- Bertrand upper bound $q_1 < 8 K_{n,t}$ for $t \ge 1$ and $n \ge t + 1$. -/
theorem pidQ1_lt {n t : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    pidQ1 n t < 8 * residualDegreeBound n t :=
  twoStageQ1_lt (le_trans (by omega) (le_residualDegreeBound ht hn))

/-- Inner PID syndrome $\kappa_{n,t}(\pi) = (\nu_n(\pi), c_{2,\nu_n(\pi)}(\pi)) \in
\mathbb{Z}_n^2 \times \mathbb{F}_{q_1}^2$ (`eq:inner-syndrome`). -/
def innerPIDSyndrome (n t : ℕ) (π : Equiv.Perm (Fin n)) :
    ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t) :=
  let v := singlePIDSyndrome n π
  let c2 := twoStageFingerprintColor (pidResidualGraph n t v)
    (fun x ↦ lehmerRank x.1) n (residualDegreeBound n t) ⟨π, rfl⟩
  (v.1, v.2, c2.1, c2.2)

/-- Cardinality $M_{n,t} = n^2 q_1^2$ of the inner PID syndrome space (`thm:inner-pid-syndrome`). -/
def innerPIDSpaceCard (n t : ℕ) : ℕ := n ^ 2 * (pidQ1 n t) ^ 2

/-- Constant $C_t = 64 ((t - 1)!)^2$ in the inner PID syndrome space bound
(`thm:inner-pid-syndrome`). -/
def innerPIDConst (t : ℕ) : ℕ := 64 * ((t - 1).factorial) ^ 2

/-- Exact cardinality of the inner PID syndrome codomain equals $M_{n,t}$ for $n \ge 1$. -/
theorem card_innerPIDSyndrome_codomain (n t : ℕ) [NeZero n] :
    Fintype.card (ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) =
      innerPIDSpaceCard n t := by
  simp only [Fintype.card_prod, ZMod.card, innerPIDSpaceCard]; ring

private lemma innerPIDSyndrome_c2_eq {n t : ℕ} {v₁ v₂ : ZMod n × ZMod n} (hv : v₂ = v₁)
    {π σ : Equiv.Perm (Fin n)} (hπ : singlePIDSyndrome n π = v₁) (hσ : singlePIDSyndrome n σ = v₂)
    (hc : twoStageFingerprintColor (pidResidualGraph n t v₁) (fun x ↦ lehmerRank x.1) n
        (residualDegreeBound n t) ⟨π, hπ⟩ =
      twoStageFingerprintColor (pidResidualGraph n t v₂) (fun x ↦ lehmerRank x.1) n
        (residualDegreeBound n t) ⟨σ, hσ⟩) :
    twoStageFingerprintColor (pidResidualGraph n t v₁) (fun x ↦ lehmerRank x.1) n
        (residualDegreeBound n t) ⟨π, hπ⟩ =
      twoStageFingerprintColor (pidResidualGraph n t v₁) (fun x ↦ lehmerRank x.1) n
        (residualDegreeBound n t) ⟨σ, hσ.trans hv⟩ := by
  subst hv; exact hc

/-- **Inner PID Syndrome Code Property** (`thm:inner-pid-syndrome`): for $t \ge 1$ and
$n \ge t + 1$, every syndrome class of $\kappa_{n,t}$ corrects up to $t$ PIDs. -/
theorem innerPIDSyndrome_fiber_isPIDCode {n t : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n)
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) :
    IsPIDCode t (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ innerPIDSyndrome n t π = γ) := by
  rw [isPIDCode_iff_isIndepSet (by omega : t ≤ n)]
  intro π hπ σ hσ _ hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ hσ
  have heq : innerPIDSyndrome n t π = innerPIDSyndrome n t σ := hπ.trans hσ.symm
  have hv : singlePIDSyndrome n σ = singlePIDSyndrome n π :=
    Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun p ↦ p.2.1) heq).symm
  have hc : twoStageFingerprintColor (pidResidualGraph n t (singlePIDSyndrome n π))
        (fun x ↦ lehmerRank x.1) n (residualDegreeBound n t) ⟨π, rfl⟩ =
      twoStageFingerprintColor (pidResidualGraph n t (singlePIDSyndrome n σ))
        (fun x ↦ lehmerRank x.1) n (residualDegreeBound n t) ⟨σ, rfl⟩ :=
    Prod.ext (congrArg (fun p ↦ p.2.2.1) heq) (congrArg (fun p ↦ p.2.2.2) heq)
  exact twoStageFingerprintColor_proper (pidResidualGraph n t (singlePIDSyndrome n π))
    (c0 := fun x ↦ lehmerRank x.1) (n := n) (K := residualDegreeBound n t)
    (by omega) (le_residualDegreeBound ht hn) le_rfl
    (pidResidualGraph_degree_le ht (by omega) (singlePIDSyndrome n π))
    (fun x y hxy hrank ↦ hxy.1 (lehmerRank_injective n hrank))
    ⟨π, rfl⟩ ⟨σ, hv⟩ hadj (innerPIDSyndrome_c2_eq hv rfl rfl hc)

/-- **Inner PID Syndrome Space Bound** (`thm:inner-pid-syndrome`): for $t \ge 1$ and $n \ge t + 1$,
$M_{n,t} < 64 n^2 K_{n,t}^2 \le C_t n^{6t-2}$. -/
theorem innerPIDSpaceCard_lt {n t : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) :
    innerPIDSpaceCard n t < 64 * n ^ 2 * (residualDegreeBound n t) ^ 2 ∧
      64 * n ^ 2 * (residualDegreeBound n t) ^ 2 ≤ innerPIDConst t * n ^ (6 * t - 2) := by
  have hq1 := twoStageQ1_sq_lt (le_trans (by omega) (le_residualDegreeBound ht hn))
  constructor
  · calc innerPIDSpaceCard n t = n ^ 2 * (pidQ1 n t) ^ 2 := rfl
      _ < n ^ 2 * (64 * (residualDegreeBound n t) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hq1 (Nat.pow_pos (by omega))
      _ = 64 * n ^ 2 * (residualDegreeBound n t) ^ 2 := by ring
  · have hK2 := Nat.pow_le_pow_left (residualDegreeBound_le (n := n) ht) 2
    have hexp : 2 + 2 * (3 * t - 2) = 6 * t - 2 := by omega
    calc 64 * n ^ 2 * (residualDegreeBound n t) ^ 2
        ≤ 64 * n ^ 2 * ((t - 1).factorial * n ^ (3 * t - 2)) ^ 2 := Nat.mul_le_mul_left _ hK2
      _ = 64 * ((t - 1).factorial) ^ 2 * n ^ (2 + 2 * (3 * t - 2)) := by
            rw [mul_pow, ← pow_mul, mul_comm (3 * t - 2) 2, pow_add]; ring
      _ = innerPIDConst t * n ^ (6 * t - 2) := by rw [hexp, innerPIDConst]

/-- Computable enumeration of all permutations in `Equiv.Perm (Fin n)`. -/
def permList : (n : ℕ) → List (Equiv.Perm (Fin n))
  | 0 => [1]
  | n + 1 => (List.finRange (n + 1)).flatMap fun p ↦
      (permList n).map fun ρ ↦ Equiv.Perm.decomposeFin.symm (p, ρ)

lemma mem_permList : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π ∈ permList n
  | 0, π => by simp only [permList, List.mem_singleton]; exact Subsingleton.elim π 1
  | n + 1, π => by
    simp only [permList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨(Equiv.Perm.decomposeFin π).1, (Equiv.Perm.decomposeFin π).2,
      mem_permList n _, Equiv.Perm.decomposeFin.symm_apply_apply π⟩

/-- Explicit inner PID decoder (`thm:inner-pid-syndrome`): given a descendant
$x \in \mathcal{S}_{n-s}$ and syndrome $\gamma = \kappa_{n,t}(\pi)$, searches all candidate
$s$-PID parents of $x$ and returns the unique permutation matching $\gamma$. -/
def innerPIDDecode (n t s : ℕ) (x : Equiv.Perm (Fin (n - s)))
    (γ : ZMod n × ZMod n × ZMod (pidQ1 n t) × ZMod (pidQ1 n t)) :
    Option (Equiv.Perm (Fin n)) :=
  (permList n).find? fun π ↦ decide (x ∈ pidDescendantsExact s π ∧ innerPIDSyndrome n t π = γ)

/-- Correctness of `innerPIDDecode` (`thm:inner-pid-syndrome`): for $t \ge 1$, $n \ge t + 1$, and
$s \le t$, decoding any exact-$s$ PID descendant of $\pi$ with syndrome $\kappa_{n,t}(\pi)$
uniquely recovers $\pi$. -/
theorem innerPIDDecode_eq_some {n t s : ℕ} (ht : 1 ≤ t) (hn : t + 1 ≤ n) (hs : s ≤ t)
    (π : Equiv.Perm (Fin n)) {x : Equiv.Perm (Fin (n - s))}
    (hx : x ∈ pidDescendantsExact s π) :
    innerPIDDecode n t s x (innerPIDSyndrome n t π) = some π := by
  let P : Equiv.Perm (Fin n) → Bool := fun σ ↦
    decide (x ∈ pidDescendantsExact s σ ∧ innerPIDSyndrome n t σ = innerPIDSyndrome n t π)
  have hisSome : ((permList n).find? P).isSome = true :=
    List.find?_isSome.mpr ⟨π, mem_permList n π, by simp [P, hx]⟩
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hisSome
  have hσ_prop : x ∈ pidDescendantsExact s σ ∧ innerPIDSyndrome n t σ = innerPIDSyndrome n t π := by
    simpa [P] using List.find?_some hσ
  have hcode := innerPIDSyndrome_fiber_isPIDCode ht hn (innerPIDSyndrome n t π)
  have hσ_eq : σ = π := by
    by_contra hne
    have hdisj := hcode (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_prop.2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne
    have hrefl : (finCongr (rfl : n - s = n - s)).symm.permCongr x = x := by ext i; rfl
    have hxσ : (⟨n - s, x⟩ : Σ k : ℕ, Equiv.Perm (Fin k)) ∈ pidDescendantsLe t σ :=
      mem_pidDescendantsLe_iff.mpr ⟨s, hs, rfl, by rw [hrefl]; exact hσ_prop.1⟩
    have hxπ : (⟨n - s, x⟩ : Σ k : ℕ, Equiv.Perm (Fin k)) ∈ pidDescendantsLe t π :=
      mem_pidDescendantsLe_iff.mpr ⟨s, hs, rfl, by rw [hrefl]; exact hx⟩
    exact Finset.disjoint_left.mp hdisj hxσ hxπ
  simpa [innerPIDDecode, P, hσ_eq] using hσ

end Papers.arxiv_2609_37578
