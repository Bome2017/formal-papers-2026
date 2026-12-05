module

public import PaperLib.Algebra.Universal.Polynomial
public import Papers.arxiv_2610_23478.LocalQuotients

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Infinite Axiomatic Rank in the Mirror-Word Hierarchy (`§3.3–§3.5`)

Formalizes Sections 3.3–3.5 of `arXiv:2610.23478`:
- `kernelCongruence` (`~_m`), `necessary_short_of_kernelCongruence` (`ind:lem:necessary`),
  six-element kernel class (`ind:thm:fiber`), and crossing extraction (`ind:lem:crossing`).
- Absorption normal form (`ind:lem:normal`), polynomial context linearization (`ind:lem:contexts`),
  proper-support old-factor realization (`ind:lem:realization`), sparse substitution bound
  (`ind:lem:sparse`), and the uniform variable-count obstruction (`ind:thm:bound`).
- Finite countermodels `counterModel k` (`ind:thm:finite`), infinite axiomatic rank for every
  variety in `[W_2, W_∞]` (`ind:thm:main`), `W_2 ⊆ W_n ⊆ W_∞` and `cor:individual-rank` (`n ≥ 2`),
  and identity-variable complexity bounds (`ind:cor:complexity`).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### The Six-Element Kernel Class (`§3.3`) -/

section SixElementKernel

/-- Joint evaluation kernel congruence `~_m` on `P_{Z_m}`. -/
noncomputable def kernelCongruence (m : ℕ) :
    addIdempSemiring.Congruence (PowerQuot (ZVar m)) where
  r U V := ∀ α : ZVar m → HatMirrorWordSemiring 2, evalExtensionHom α U = evalExtensionHom α V
  iseqv := ⟨fun _ _ ↦ rfl, fun h α ↦ (h α).symm, fun h₁ h₂ α ↦ (h₁ α).trans (h₂ α)⟩
  fun_equiv' {_} f {_ _} hxy := by
    cases f with
    | add =>
      intro α; change evalExtensionHom α (_ + _) = evalExtensionHom α (_ + _)
      rw [evalExtensionHom_add, evalExtensionHom_add, hxy 0 α, hxy 1 α]
    | mul =>
      intro α; change evalExtensionHom α (_ * _) = evalExtensionHom α (_ * _)
      rw [evalExtensionHom_mul, evalExtensionHom_mul, hxy 0 α, hxy 1 α]

theorem kernelCongruence_rel {m : ℕ} {U V : PowerQuot (ZVar m)} :
    kernelCongruence m U V ↔
      ∀ α : ZVar m → HatMirrorWordSemiring 2, evalExtensionHom α U = evalExtensionHom α V :=
  Iff.rfl

theorem localCongruence_le_kernelCongruence (k m : ℕ) :
    localCongruence k (ZVar m) ≤ kernelCongruence m :=
  fun _ _ h α ↦ evalExtension_eq_of_localCongruence h α

/-- Canonical power-semiring element `Q_m = Q_m(X)` in `P_{Z_m}`. -/
noncomputable def qPow (m : ℕ) : PowerQuot (ZVar m) := (qTerm m).realize PowerQuot.single
/-- Canonical power-semiring element `K_m = K_m(X)` in `P_{Z_m}`. -/
def kPow (m : ℕ) : PowerQuot (ZVar m) := (kTerm m).realize PowerQuot.single
/-- Canonical power-semiring element `R_m = R_m(X)` in `P_{Z_m}`. -/
noncomputable def rPow (m : ℕ) (hm : 1 ≤ m) : PowerQuot (ZVar m) :=
  (rTerm m hm).realize PowerQuot.single
/-- Canonical singleton element `t_m` in `P_{Z_m}`. -/
def tPow (m : ℕ) (hm : 1 ≤ m) : PowerQuot (ZVar m) := PowerQuot.singleWord (tWord m hm)
/-- Canonical singleton element `s_m` in `P_{Z_m}`. -/
def sPow (m : ℕ) (hm : 1 ≤ m) : PowerQuot (ZVar m) := PowerQuot.singleWord (sWord m hm)
/-- Full-support long-word class `λ_{Z_m}` in `overline{Z_m^+}`. -/
def lambdaFull (m : ℕ) : PQuot (ZVar m) := .long Finset.univ ⟨.a, Finset.mem_univ _⟩
/-- Singleton `{λ_{Z_m}}` in `P_{Z_m}`. -/
def lambdaFullPow (m : ℕ) : PowerQuot (ZVar m) := PowerQuot.singleton (lambdaFull m)

theorem qPow_def (m : ℕ) : qPow m = (qTerm m).realize PowerQuot.single := rfl
theorem kPow_def (m : ℕ) : kPow m = (kTerm m).realize PowerQuot.single := rfl
theorem rPow_def (m : ℕ) (hm : 1 ≤ m) : rPow m hm = (rTerm m hm).realize PowerQuot.single := rfl
theorem tPow_def (m : ℕ) (hm : 1 ≤ m) : tPow m hm = PowerQuot.singleWord (tWord m hm) := rfl
theorem sPow_def (m : ℕ) (hm : 1 ≤ m) : sPow m hm = PowerQuot.singleWord (sWord m hm) := rfl
theorem lambdaFull_def (m : ℕ) :
    lambdaFull m = PQuot.long (Finset.univ : Finset (ZVar m)) ⟨.a, Finset.mem_univ _⟩ := rfl
theorem lambdaFullPow_def (m : ℕ) : lambdaFullPow m = PowerQuot.singleton (lambdaFull m) := rfl

theorem qPow_eq_rPow_add_tPow {m : ℕ} (hm : 1 ≤ m) : qPow m = rPow m hm + tPow m hm := by
  rw [qPow_def, realize_qTerm_eq_rTerm_add_tWord hm PowerQuot.single, rPow_def, tPow_def,
    FreeSemigroup.realize_toTerm, PowerQuot.lift_single_eq]

theorem kPow_eq_lambdaFullPow (m : ℕ) : kPow m = lambdaFullPow m := by
  rw [kPow_def, realize_kTerm, PowerQuot.lift_single_eq, PowerQuot.singleWord_def,
    lambdaFullPow_def, lambdaFull_def, PQuot.ofWord_long (five_le_length_kWord m)]
  simp only [vars_kWord]

theorem mem_qPow_iff {m : ℕ} {p : PQuot (ZVar m)} :
    p ∈ qPow m ↔ ∃ w ∈ qSet m, PQuot.ofWord w = p := by
  rw [qPow_def, PowerQuot.mem_realize_single_id, wordSupport_qTerm]

theorem mem_rPow_iff {m : ℕ} {hm : 1 ≤ m} {p : PQuot (ZVar m)} :
    p ∈ rPow m hm ↔ ∃ w ∈ rSet m hm, PQuot.ofWord w = p := by
  rw [rPow_def, PowerQuot.mem_realize_single_id, wordSupport_rTerm]

@[simp] theorem mem_tPow_iff {m : ℕ} {hm : 1 ≤ m} {p : PQuot (ZVar m)} :
    p ∈ tPow m hm ↔ p = PQuot.ofWord (tWord m hm) := by
  rw [tPow_def, PowerQuot.mem_singleWord]

@[simp] theorem mem_sPow_iff {m : ℕ} {hm : 1 ≤ m} {p : PQuot (ZVar m)} :
    p ∈ sPow m hm ↔ p = PQuot.ofWord (sWord m hm) := by
  rw [sPow_def, PowerQuot.mem_singleWord]

@[simp] theorem mem_lambdaFullPow_iff {m : ℕ} {p : PQuot (ZVar m)} :
    p ∈ lambdaFullPow m ↔ p = lambdaFull m := by
  rw [lambdaFullPow_def, PowerQuot.mem_singleton]

theorem ofWord_mem_rPow_iff {m : ℕ} {hm : 1 ≤ m} {w : FreeSemigroup (ZVar m)}
    (hw : w.length ≤ 4) : PQuot.ofWord w ∈ rPow m hm ↔ w ∈ rSet m hm := by
  rw [mem_rPow_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ (PQuot.ofWord_inj_of_le_four hw heq.symm) ▸ hu,
    fun h ↦ ⟨w, h, rfl⟩⟩

theorem ofWord_ne_lambdaFull {m : ℕ} {w : FreeSemigroup (ZVar m)} (hw : w.length ≤ 4) :
    PQuot.ofWord w ≠ lambdaFull m := by
  rw [lambdaFull_def, PQuot.ofWord_short hw]; exact PQuot.short_ne_long _ _ _ _

theorem evalExtensionHom_qPow {m : ℕ} (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (qPow m) = (qTerm m).realize α := by
  simpa [qPow_def, Function.comp_def] using evalExtensionHom_realize_single α id (qTerm m)

theorem evalExtensionHom_kPow {m : ℕ} (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (kPow m) = (kTerm m).realize α := by
  simp [kPow_def]

theorem evalExtensionHom_rPow {m : ℕ} (hm : 1 ≤ m) (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (rPow m hm) = (rTerm m hm).realize α := by
  simpa [rPow_def, Function.comp_def] using evalExtensionHom_realize_single α id (rTerm m hm)

theorem evalExtensionHom_tPow {m : ℕ} (hm : 1 ≤ m) (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (tPow m hm) = FreeSemigroup.lift α (tWord m hm) := by
  rw [tPow_def, evalExtensionHom_singleWord]

theorem evalExtensionHom_sPow {m : ℕ} (hm : 1 ≤ m) (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (sPow m hm) = FreeSemigroup.lift α (sWord m hm) := by
  rw [sPow_def, evalExtensionHom_singleWord]

theorem evalExtensionHom_lambdaFullPow {m : ℕ} (α : ZVar m → HatMirrorWordSemiring 2) :
    evalExtensionHom α (lambdaFullPow m) = evalPQuot α (lambdaFull m) := by
  rw [lambdaFullPow_def, evalExtensionHom_singleton]

private lemma word2_abba_ne_zero : word2abba ≠ ZeroAdjunction.zero := by
  rw [word2abba_eq]; exact hatWord2_ne_zero

private lemma natLE_zero_hatWord2_false {l : List ℕ} {hne : l ≠ []} {hsub : l <:+: [0, 1, 1, 0]} :
    ¬ natLE (hatWord2 l hne hsub) ZeroAdjunction.zero := by
  rw [natLE_iff, ZeroAdjunction.add_zero]; exact hatWord2_ne_zero

private lemma not_natLE_hatTop_word2abba : ¬ natLE (hatTop 2) word2abba := by
  rw [natLE_iff, hatTop_add_left, word2abba_eq]; exact hatWord2_ne_hatTop.symm

private lemma exists_mem_of_eval_bound {m : ℕ} {U : PowerQuot (ZVar m)}
    (hU : kernelCongruence m (qPow m) U)
    (α : ZVar m → HatMirrorWordSemiring 2)
    (T : Finset (PQuot (ZVar m)))
    (bd : HatMirrorWordSemiring 2)
    (hbad : ¬ natLE (evalExtensionHom α (qPow m)) bd)
    (hzero_le : natLE ZeroAdjunction.zero bd)
    (hsafe : ∀ p ∈ U, p ∉ T → natLE (evalPQuot α p) bd) :
    ∃ p ∈ T, p ∈ U := by
  by_contra hnone; push Not at hnone
  have hle : natLE (evalExtensionHom α U) bd := by
    by_cases hne : U.toFinset.Nonempty
    · have h1 : evalExtensionHom α U = finsetSum U.toFinset hne (evalPQuot α) := by
        conv_lhs => rw [PowerQuot.eq_finsetSum_singleton hne]
        rw [hom_map_finsetSum]
        exact finsetSum_congr hne hne rfl fun p _ ↦ evalExtensionHom_singleton α p
      rw [h1, finsetSum_natLE_iff]
      intro p hp; exact hsafe p hp (fun hpT ↦ hnone p hpT hp)
    · rw [PowerQuot.eq_zero_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hne),
        evalExtensionHom_zero]
      exact hzero_le
  rw [← hU α] at hle; exact hbad hle

private lemma evalPQuot_lambdaFull (m : ℕ) (α : ZVar m → HatMirrorWordSemiring 2) :
    evalPQuot α (lambdaFull m) =
      @ite _ (∃ x ∈ (Finset.univ : Finset (ZVar m)), α x = ZeroAdjunction.zero)
        (Classical.propDecidable _) ZeroAdjunction.zero (hatTop 2) :=
  evalPQuot_long α Finset.univ ⟨.a, Finset.mem_univ _⟩

private lemma evalPQuot_lambdaFull_eq_zero {m : ℕ} (α : ZVar m → HatMirrorWordSemiring 2)
    {z : ZVar m} (hz : α z = ZeroAdjunction.zero) :
    evalPQuot α (lambdaFull m) = ZeroAdjunction.zero := by
  rw [evalPQuot_lambdaFull]
  split_ifs with hex
  · rfl
  · exact False.elim (hex ⟨z, Finset.mem_univ z, hz⟩)

private lemma hatMirrorWord2_add_word2abba_eq_top {x : HatMirrorWordSemiring 2}
    (hx : x = hatTop 2) : word2abba + x = hatTop 2 := by
  rw [hx, add_hatTop_right]

/-- **Lemma `ind:lem:necessary` (Necessary short monomials)**: if `U ~_m Q_m` (`m ≥ 2`), then
every element of `U` lies in `S_m ∪ {λ_{Z_m}}`, every monomial of `R_m` belongs to `U`, and at
least one of `t_m, s_m` belongs to `U`. -/
theorem necessary_short_of_kernelCongruence {m : ℕ} (hm : 2 ≤ m)
    {U : PowerQuot (ZVar m)} (hU : kernelCongruence m (qPow m) U) :
    (∀ p ∈ U, (∃ w ∈ sSet m (by omega), p = PQuot.ofWord w) ∨ p = lambdaFull m) ∧
    (∀ w ∈ rSet m (by omega), PQuot.ofWord w ∈ U) ∧
    (PQuot.ofWord (tWord m (by omega)) ∈ U ∨ PQuot.ofWord (sWord m (by omega)) ∈ U) := by
  have hm1 : 1 ≤ m := by omega
  have hsub : ∀ p ∈ U, (∃ w ∈ sSet m hm1, p = PQuot.ofWord w) ∨ p = lambdaFull m := by
    intro p hp
    have hsat : SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m)
        (addTerm (qTerm m) (match p with
          | .short w _ => w
          | .long C hC => PQuot.longWord C hC).toTerm) := fun α ↦ by
      have hle := evalExtensionHom_natLE_of_mem α hp
      rw [← hU α, evalExtensionHom_qPow] at hle
      rw [realize_addTerm, FreeSemigroup.realize_toTerm, eq_comm, add_comm, ← natLE_iff]
      cases p with
      | short w hw => simpa [evalPQuot_short] using hle
      | long C hC =>
        rw [← PQuot.ofWord_longWord C hC, evalPQuot_ofWord] at hle; exact hle
    cases p with
    | short w hw =>
      left; refine ⟨w, (short_absorb_qTerm_iff hm hw).mp hsat, (PQuot.ofWord_short hw).symm⟩
    | long C hC =>
      right
      have huniv := (long_absorb_qTerm_iff hm (PQuot.five_le_length_longWord C hC)).mp hsat
      rw [PQuot.vars_longWord] at huniv; subst huniv; rfl
  have hU_sub_natLE : ∀ (α : ZVar m → HatMirrorWordSemiring 2) (bd : HatMirrorWordSemiring 2)
      (T : Finset (PQuot (ZVar m)))
      (hz : ∃ z : ZVar m, α z = ZeroAdjunction.zero) (hbd0 : natLE ZeroAdjunction.zero bd)
      (hT : ∀ w ∈ sSet m hm1, PQuot.ofWord w ∉ T → natLE (FreeSemigroup.lift α w) bd),
      ∀ p ∈ U, p ∉ T → natLE (evalPQuot α p) bd := fun α bd T ⟨z, hz⟩ hbd0 hT p hpU hpT ↦ by
    rcases hsub p hpU with ⟨w, hw, rfl⟩ | rfl
    · rw [evalPQuot_ofWord]; exact hT w hw hpT
    · rw [evalPQuot_lambdaFull_eq_zero α hz]; exact hbd0
  have hq_natLE : ∀ (α : ZVar m → HatMirrorWordSemiring 2) (val : HatMirrorWordSemiring 2),
      (∀ w ∈ qSet m, natLE (FreeSemigroup.lift α w) val) →
      (∃ w ∈ qSet m, FreeSemigroup.lift α w = val) →
      evalExtensionHom α (qPow m) = val := fun α val hle ⟨w₀, hw₀, heq⟩ ↦ by
    rw [evalExtensionHom_qPow, realize_qTerm]
    exact natLE_antisymm ((finsetSum_natLE_iff _ _).mpr hle)
      (heq ▸ natLE_finsetSum (qSet_nonempty m) _ hw₀)
  have h0_le : ∀ x : HatMirrorWordSemiring 2, natLE ZeroAdjunction.zero x :=
    zeroAdjunction_natLE_zero
  have hm0 : m ≠ 0 := by omega
  have hleft_in : PQuot.ofWord (wLeftAnchor m) ∈ U := by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a
      | .b i => if i.1 = 0 then word2b else ZeroAdjunction.zero
      | .c _ => ZeroAdjunction.zero
    have hα_l : FreeSemigroup.lift α (wLeftAnchor m) = word2abba := by
      rw [lift_wLeftAnchor]; simp [α, word2_abba_mul]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ wLeftAnchor m →
        FreeSemigroup.lift α w = ZeroAdjunction.zero := fun w hw hne ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [lift_sWord]; simp [α]
      · exact False.elim (hne rfl)
      · rw [lift_wRightAnchor]; simp [α, hm0]
      · rw [lift_wEdge1]; simp [α]
      · rw [lift_wEdge2]; simp [α]
    have hq : evalExtensionHom α (qPow m) = word2abba :=
      hq_natLE α word2abba (fun w hw ↦ by
        by_cases h : w = wLeftAnchor m
        · exact (h ▸ hα_l) ▸ natLE_refl _
        · rw [hα_other w (Finset.mem_insert_of_mem hw) h]; exact h0_le _)
        ⟨wLeftAnchor m, mem_qSet_iff.mpr (Or.inl rfl), hα_l⟩
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α {PQuot.ofWord (wLeftAnchor m)}
      ZeroAdjunction.zero (by rw [hq, word2abba_eq]; exact natLE_zero_hatWord2_false) (natLE_refl _)
      (hU_sub_natLE α ZeroAdjunction.zero {PQuot.ofWord (wLeftAnchor m)}
        ⟨.c ⟨0, by omega⟩, rfl⟩ (natLE_refl _) fun w hw hp ↦ by
          rw [hα_other w hw (fun e ↦ hp (Finset.mem_singleton.mpr (congrArg PQuot.ofWord e)))])
    rw [Finset.mem_singleton] at hpT; exact hpT ▸ hpU
  have hright_in : PQuot.ofWord (wRightAnchor m) ∈ U := by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a | .b i => if i = Fin.last m then word2bb else ZeroAdjunction.zero
      | .c _ => ZeroAdjunction.zero
    have hα_r : FreeSemigroup.lift α (wRightAnchor m) = word2abba := by
      rw [lift_wRightAnchor]; simp [α, word2_abb_a_mul]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ wRightAnchor m →
        FreeSemigroup.lift α w = ZeroAdjunction.zero := fun w hw hne ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [lift_sWord]; simp [α]
      · rw [lift_wLeftAnchor]
        have h0n : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [α, h0n]
      · exact False.elim (hne rfl)
      · rw [lift_wEdge1]; simp [α]
      · rw [lift_wEdge2]; simp [α]
    have hq : evalExtensionHom α (qPow m) = word2abba :=
      hq_natLE α word2abba (fun w hw ↦ by
        by_cases h : w = wRightAnchor m
        · exact (h ▸ hα_r) ▸ natLE_refl _
        · rw [hα_other w (Finset.mem_insert_of_mem hw) h]; exact h0_le _)
        ⟨wRightAnchor m, mem_qSet_iff.mpr (Or.inr (Or.inl rfl)), hα_r⟩
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α {PQuot.ofWord (wRightAnchor m)}
      ZeroAdjunction.zero (by rw [hq, word2abba_eq]; exact natLE_zero_hatWord2_false) (natLE_refl _)
      (hU_sub_natLE α ZeroAdjunction.zero {PQuot.ofWord (wRightAnchor m)}
        ⟨.c ⟨0, by omega⟩, rfl⟩ (natLE_refl _) fun w hw hp ↦ by
          rw [hα_other w hw (fun e ↦ hp (Finset.mem_singleton.mpr (congrArg PQuot.ofWord e)))])
    rw [Finset.mem_singleton] at hpT; exact hpT ▸ hpU
  have he1_zero_in : PQuot.ofWord (wEdge1 m ⟨0, by omega⟩) ∈ U := by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a
      | .b i => if i.1 = 0 then word2b else ZeroAdjunction.zero
      | .c i => if i.1 = 0 then word2a else ZeroAdjunction.zero
    have hα_e : FreeSemigroup.lift α (wEdge1 m ⟨0, by omega⟩) = hatTop 2 := by
      rw [lift_wEdge1]; simp [α, word2_aba_eq_top]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ wEdge1 m ⟨0, by omega⟩ →
        natLE (FreeSemigroup.lift α w) word2abba := fun w hw hne ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [lift_sWord]; simp [α, hm0]
      · rw [lift_wLeftAnchor]
        have hval : α .a * α (.b 0) * α (.b 0) * α .a = word2abba := by
          simp [α, word2_abba_mul]
        exact hval ▸ natLE_refl _
      · rw [lift_wRightAnchor]; simp [α, hm0]
      · rw [lift_wEdge1]
        have hi : i.1 ≠ 0 := fun h ↦ hne (congrArg (wEdge1 m) (Fin.ext h))
        simp [α, hi]
      · rw [lift_wEdge2]; simp [α]
    have hq : evalExtensionHom α (qPow m) = hatTop 2 :=
      hq_natLE α (hatTop 2) (fun w _ ↦ by rw [natLE_iff, add_hatTop_right])
        ⟨wEdge1 m ⟨0, by omega⟩, mem_qSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩))),
          hα_e⟩
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α {PQuot.ofWord (wEdge1 m ⟨0, by omega⟩)}
      word2abba (by rw [hq]; exact not_natLE_hatTop_word2abba) (h0_le _)
      (hU_sub_natLE α word2abba {PQuot.ofWord (wEdge1 m ⟨0, by omega⟩)}
        ⟨.b (Fin.last m), by simp [α, hm0]⟩
        (h0_le _) fun w hw hp ↦
          hα_other w hw (fun e ↦ hp (Finset.mem_singleton.mpr (congrArg PQuot.ofWord e))))
    rw [Finset.mem_singleton] at hpT; exact hpT ▸ hpU
  have he1_pos_in : ∀ i : Fin m, 1 ≤ i.1 → PQuot.ofWord (wEdge1 m i) ∈ U := fun i hi ↦ by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a
      | .b b => if b = i.castSucc then word2b else ZeroAdjunction.zero
      | .c c => if c = i then word2ba else ZeroAdjunction.zero
    have hα_e : FreeSemigroup.lift α (wEdge1 m i) = word2abba := by
      rw [lift_wEdge1]; simp [α, word2_ab_ba_mul]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ wEdge1 m i →
        FreeSemigroup.lift α w = ZeroAdjunction.zero := fun w hw hne ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [lift_sWord]
        have hbl : Fin.last m ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [α, hbl]
      · rw [lift_wLeftAnchor]
        have hb0 : (0 : Fin (m + 1)) ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [α, hb0]
      · rw [lift_wRightAnchor]
        have hbl : Fin.last m ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [α, hbl]
      · rw [lift_wEdge1]
        have hji : j ≠ i := fun h ↦ hne (congrArg (wEdge1 m) h)
        simp [α, hji]
      · rw [lift_wEdge2]
        by_cases hji : j = i
        · subst hji
          have hs : j.succ ≠ j.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          simp [α, hs]
        · simp [α, hji]
    have hq : evalExtensionHom α (qPow m) = word2abba :=
      hq_natLE α word2abba (fun w hw ↦ by
        by_cases h : w = wEdge1 m i
        · exact (h ▸ hα_e) ▸ natLE_refl _
        · rw [hα_other w (Finset.mem_insert_of_mem hw) h]; exact h0_le _)
        ⟨wEdge1 m i, mem_qSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), hα_e⟩
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α {PQuot.ofWord (wEdge1 m i)}
      ZeroAdjunction.zero (by rw [hq, word2abba_eq]; exact natLE_zero_hatWord2_false) (natLE_refl _)
      (hU_sub_natLE α ZeroAdjunction.zero {PQuot.ofWord (wEdge1 m i)}
        ⟨.b 0, by simp [α, show (0 : Fin (m + 1)) ≠ i.castSucc by
          intro h; have := congrArg Fin.val h; simp at this; omega]⟩
        (natLE_refl _) fun w hw hp ↦ by
          rw [hα_other w hw (fun e ↦ hp (Finset.mem_singleton.mpr (congrArg PQuot.ofWord e)))])
    rw [Finset.mem_singleton] at hpT; exact hpT ▸ hpU
  have he2_lt_in : ∀ i : Fin m, i.1 + 1 < m → PQuot.ofWord (wEdge2 m i) ∈ U := fun i hi ↦ by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a
      | .b b => if b = i.succ then word2b else ZeroAdjunction.zero
      | .c c => if c = i then word2ba else ZeroAdjunction.zero
    have hα_e : FreeSemigroup.lift α (wEdge2 m i) = word2abba := by
      rw [lift_wEdge2]; simp [α, word2_ab_ba_mul]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ wEdge2 m i →
        FreeSemigroup.lift α w = ZeroAdjunction.zero := fun w hw hne ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [lift_sWord]
        have hbl : Fin.last m ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [α, hbl]
      · rw [lift_wLeftAnchor]
        have hb0 : (0 : Fin (m + 1)) ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [α, hb0]
      · rw [lift_wRightAnchor]
        have hbl : Fin.last m ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [α, hbl]
      · rw [lift_wEdge1]
        by_cases hji : j = i
        · subst hji
          have hc : j.castSucc ≠ j.succ := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          simp [α, hc]
        · simp [α, hji]
      · rw [lift_wEdge2]
        have hji : j ≠ i := fun h ↦ hne (congrArg (wEdge2 m) h)
        simp [α, hji]
    have hq : evalExtensionHom α (qPow m) = word2abba :=
      hq_natLE α word2abba (fun w hw ↦ by
        by_cases h : w = wEdge2 m i
        · exact (h ▸ hα_e) ▸ natLE_refl _
        · rw [hα_other w (Finset.mem_insert_of_mem hw) h]; exact h0_le _)
        ⟨wEdge2 m i, mem_qSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))), hα_e⟩
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α {PQuot.ofWord (wEdge2 m i)}
      ZeroAdjunction.zero (by rw [hq, word2abba_eq]; exact natLE_zero_hatWord2_false) (natLE_refl _)
      (hU_sub_natLE α ZeroAdjunction.zero {PQuot.ofWord (wEdge2 m i)}
        ⟨.b 0, by simp [α, show (0 : Fin (m + 1)) ≠ i.succ by
          intro h; have := congrArg Fin.val h; simp at this]⟩
        (natLE_refl _) fun w hw hp ↦ by
          rw [hα_other w hw (fun e ↦ hp (Finset.mem_singleton.mpr (congrArg PQuot.ofWord e)))])
    rw [Finset.mem_singleton] at hpT; exact hpT ▸ hpU
  have hr_in : ∀ w ∈ rSet m hm1, PQuot.ofWord w ∈ U := fun w hw ↦ by
    rw [mem_rSet_iff, mem_qSet_iff] at hw
    rcases hw with ⟨hne, rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact hleft_in
    · exact hright_in
    · by_cases hi0 : i.1 = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        exact hi' ▸ he1_zero_in
      · exact he1_pos_in i (by omega)
    · by_cases him : i.1 + 1 < m
      · exact he2_lt_in i him
      · exfalso; apply hne
        have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by
          change i.1 = m - 1; have := i.isLt; omega)
        rw [hi]; rfl
  have hts_in : PQuot.ofWord (tWord m hm1) ∈ U ∨ PQuot.ofWord (sWord m hm1) ∈ U := by
    let α : ZVar m → HatMirrorWordSemiring 2
      | .a => word2a
      | .b b => if b = Fin.last m then word2bb else ZeroAdjunction.zero
      | .c c => if c = ⟨m - 1, by omega⟩ then word2b else ZeroAdjunction.zero
    have hα_t : FreeSemigroup.lift α (tWord m hm1) = hatTop 2 := by
      rw [lift_tWord]; simp [α, word2_abbb_eq_top]
    have hα_other : ∀ w ∈ sSet m hm1, w ≠ tWord m hm1 → w ≠ sWord m hm1 →
        natLE (FreeSemigroup.lift α w) word2abba := fun w hw hnt hns ↦ by
      rw [mem_sSet_iff, mem_qSet_iff] at hw
      rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact False.elim (hns rfl)
      · rw [lift_wLeftAnchor]
        have hb0 : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [α, hb0]
      · have hrw : α .a * α (.b (Fin.last m)) * α .a = word2abba := by
          simp [α, word2_abb_a_mul]
        rw [lift_wRightAnchor, hrw]
      · rw [lift_wEdge1]
        have hbl : i.castSucc ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [α, hbl]
      · rw [lift_wEdge2]
        have hic : i ≠ ⟨m - 1, by omega⟩ := fun h ↦ hnt (by subst h; rfl)
        have his : i.succ ≠ Fin.last m := fun h ↦ hic (Fin.ext (by
          have hval := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_last] at hval
          change i.1 = m - 1; omega))
        simp [α, hic, his]
    have hq : evalExtensionHom α (qPow m) = hatTop 2 :=
      hq_natLE α (hatTop 2) (fun w _ ↦ by rw [natLE_iff, add_hatTop_right])
        ⟨tWord m hm1, tWord_mem_qSet hm1, hα_t⟩
    let T : Finset (PQuot (ZVar m)) := {PQuot.ofWord (tWord m hm1), PQuot.ofWord (sWord m hm1)}
    obtain ⟨p, hpT, hpU⟩ := exists_mem_of_eval_bound hU α T word2abba
      (by rw [hq]; exact not_natLE_hatTop_word2abba) (h0_le _)
      (hU_sub_natLE α word2abba T ⟨.b 0, by
        simp [α, show (0 : Fin (m + 1)) ≠ Fin.last m by
          intro h; have := congrArg Fin.val h; simp at this; omega]⟩ (h0_le _) fun w hw hp ↦
        hα_other w hw (fun h ↦ hp (by simp [T, h])) (fun h ↦ hp (by simp [T, h])))
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl <;> [exact Or.inl hpU; exact Or.inr hpU]
  exact ⟨hsub, hr_in, hts_in⟩

/-- The three short representatives `F_m = {R_m + t_m, R_m + s_m, R_m + t_m + s_m}`. -/
noncomputable def fiberShortSet (m : ℕ) (hm : 1 ≤ m) : Finset (PowerQuot (ZVar m)) :=
  {rPow m hm + tPow m hm, rPow m hm + sPow m hm, rPow m hm + tPow m hm + sPow m hm}

/-- The three long-adjoined representatives `F_m + λ_{Z_m}`. -/
noncomputable def fiberLongSet (m : ℕ) (hm : 1 ≤ m) : Finset (PowerQuot (ZVar m)) :=
  (fiberShortSet m hm).image (· + lambdaFullPow m)

theorem mem_fiberShortSet_iff {m : ℕ} {hm : 1 ≤ m} {U : PowerQuot (ZVar m)} :
    U ∈ fiberShortSet m hm ↔
      U = rPow m hm + tPow m hm ∨ U = rPow m hm + sPow m hm ∨
        U = rPow m hm + tPow m hm + sPow m hm := by
  simp only [fiberShortSet, Finset.mem_insert, Finset.mem_singleton]

theorem mem_fiberLongSet_iff {m : ℕ} {hm : 1 ≤ m} {U : PowerQuot (ZVar m)} :
    U ∈ fiberLongSet m hm ↔ ∃ F ∈ fiberShortSet m hm, F + lambdaFullPow m = U := by
  simp only [fiberLongSet, Finset.mem_image]

theorem mem_sSet_of_mem_fiberShortSet {m : ℕ} {hm : 1 ≤ m} {U : PowerQuot (ZVar m)}
    (hU : U ∈ fiberShortSet m hm) {p : PQuot (ZVar m)} (hp : p ∈ U) :
    ∃ w ∈ sSet m hm, p = PQuot.ofWord w := by
  rw [mem_fiberShortSet_iff] at hU
  rcases hU with rfl | rfl | rfl
  · simp only [PowerQuot.mem_add, mem_rPow_iff, mem_tPow_iff] at hp
    rcases hp with ⟨w, hw, rfl⟩ | rfl
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hw), rfl⟩
    · exact ⟨tWord m hm, Finset.mem_insert_of_mem (tWord_mem_qSet hm), rfl⟩
  · simp only [PowerQuot.mem_add, mem_rPow_iff, mem_sPow_iff] at hp
    rcases hp with ⟨w, hw, rfl⟩ | rfl
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hw), rfl⟩
    · exact ⟨sWord m hm, by simp, rfl⟩
  · simp only [PowerQuot.mem_add, mem_rPow_iff, mem_tPow_iff, mem_sPow_iff] at hp
    rcases hp with (⟨w, hw, rfl⟩ | rfl) | rfl
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hw), rfl⟩
    · exact ⟨tWord m hm, Finset.mem_insert_of_mem (tWord_mem_qSet hm), rfl⟩
    · exact ⟨sWord m hm, by simp, rfl⟩

theorem lambdaFull_notMem_of_mem_fiberShortSet {m : ℕ} {hm : 1 ≤ m} {U : PowerQuot (ZVar m)}
    (hU : U ∈ fiberShortSet m hm) : lambdaFull m ∉ U := fun h ↦ by
  obtain ⟨w, hw, heq⟩ := mem_sSet_of_mem_fiberShortSet hU h
  exact ofWord_ne_lambdaFull (length_mem_sSet_le_four hw) heq.symm

theorem lambdaFull_mem_of_mem_fiberLongSet {m : ℕ} {hm : 1 ≤ m} {U : PowerQuot (ZVar m)}
    (hU : U ∈ fiberLongSet m hm) : lambdaFull m ∈ U := by
  obtain ⟨F, _, rfl⟩ := mem_fiberLongSet_iff.mp hU
  exact PowerQuot.mem_add.mpr (Or.inr (mem_lambdaFullPow_iff.mpr rfl))

theorem disjoint_fiberShortSet_fiberLongSet {m : ℕ} (hm : 1 ≤ m) :
    Disjoint (fiberShortSet m hm) (fiberLongSet m hm) :=
  Finset.disjoint_left.mpr fun _ hS hL ↦
    lambdaFull_notMem_of_mem_fiberShortSet hS (lambdaFull_mem_of_mem_fiberLongSet hL)

theorem qPow_mem_fiberShortSet {m : ℕ} (hm : 1 ≤ m) : qPow m ∈ fiberShortSet m hm := by
  rw [qPow_eq_rPow_add_tPow hm, mem_fiberShortSet_iff]; exact Or.inl rfl

theorem qPow_add_kPow_mem_fiberLongSet {m : ℕ} (hm : 1 ≤ m) :
    qPow m + kPow m ∈ fiberLongSet m hm := by
  rw [mem_fiberLongSet_iff, kPow_eq_lambdaFullPow]
  exact ⟨qPow m, qPow_mem_fiberShortSet hm, rfl⟩

/-- **Theorem `ind:thm:fiber` (The six-element kernel class)**: for `m ≥ 2`,
`[Q_m]_{~_m} = F_m ∪̇ (F_m + λ_{Z_m})` and this equivalence class has cardinality `6`. -/
theorem kernelCongruence_qPow_iff {m : ℕ} (hm : 2 ≤ m) {U : PowerQuot (ZVar m)} :
    kernelCongruence m (qPow m) U ↔
      U ∈ fiberShortSet m (by omega) ∨ U ∈ fiberLongSet m (by omega) := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hU
    obtain ⟨hsub, hr_in, hts_in⟩ := necessary_short_of_kernelCongruence hm hU
    let t := PQuot.ofWord (tWord m hm1)
    let s := PQuot.ofWord (sWord m hm1)
    have hcore : (∃ F ∈ fiberShortSet m hm1,
        (∀ p, p ∈ F ↔ p ∈ U ∧ p ≠ lambdaFull m)) := by
      have h_eq_short : ∀ F ∈ fiberShortSet m hm1,
          (t ∈ F ↔ t ∈ U) → (s ∈ F ↔ s ∈ U) →
          ∀ p, p ∈ F ↔ p ∈ U ∧ p ≠ lambdaFull m := fun F hF htF hsF p ↦ by
        constructor
        · intro hpF
          obtain ⟨w, hw, rfl⟩ := mem_sSet_of_mem_fiberShortSet hF hpF
          refine ⟨?_, ofWord_ne_lambdaFull (length_mem_sSet_le_four hw)⟩
          rw [mem_sSet_iff] at hw; rcases hw with rfl | hq
          · exact hsF.mp hpF
          · by_cases hwt : w = tWord m hm1
            · subst hwt; exact htF.mp hpF
            · exact hr_in w (mem_rSet_iff.mpr ⟨hwt, hq⟩)
        · rintro ⟨hpU, hneL⟩
          rcases hsub p hpU with ⟨w, hw, rfl⟩ | rfl
          · rw [mem_sSet_iff] at hw; rcases hw with rfl | hq
            · exact hsF.mpr hpU
            · by_cases hwt : w = tWord m hm1
              · subst hwt; exact htF.mpr hpU
              · have hpR : PQuot.ofWord w ∈ rPow m hm1 :=
                  (ofWord_mem_rPow_iff (length_mem_sSet_le_four (hm := hm1)
                    (Finset.mem_insert_of_mem hq))).mpr
                    (mem_rSet_iff.mpr ⟨hwt, hq⟩)
                rw [mem_fiberShortSet_iff] at hF
                rcases hF with rfl | rfl | rfl <;> simp only [PowerQuot.mem_add, hpR, true_or]
          · exact False.elim (hneL rfl)
      have htnR : t ∉ rPow m hm1 := fun h ↦ by
        rw [ofWord_mem_rPow_iff (length_mem_sSet_le_four (hm := hm1)
          (Finset.mem_insert_of_mem (tWord_mem_qSet hm1)))] at h
        exact tWord_notMem_rSet hm1 h
      have hsnR : s ∉ rPow m hm1 := fun h ↦ by
        rw [ofWord_mem_rPow_iff (length_mem_sSet_le_four (hm := hm1)
          (Finset.mem_insert_self _ _))] at h
        exact sWord_notMem_rSet hm1 h
      have hts_ne : t ≠ s := fun h ↦ sWord_ne_tWord hm1 (PQuot.ofWord_inj_of_le_four
        (length_mem_sSet_le_four (hm := hm1)
          (Finset.mem_insert_of_mem (tWord_mem_qSet hm1))) h).symm
      by_cases htU : t ∈ U <;> by_cases hsU : s ∈ U
      · refine ⟨rPow m hm1 + tPow m hm1 + sPow m hm1,
          mem_fiberShortSet_iff.mpr (Or.inr (Or.inr rfl)), h_eq_short _
            (mem_fiberShortSet_iff.mpr (Or.inr (Or.inr rfl)))
            (by simp [t, htU]) (by simp [s, hsU])⟩
      · refine ⟨rPow m hm1 + tPow m hm1, mem_fiberShortSet_iff.mpr (Or.inl rfl), h_eq_short _
          (mem_fiberShortSet_iff.mpr (Or.inl rfl))
          (by simp [t, htU])
          (by simp only [PowerQuot.mem_add, mem_tPow_iff, hsU, hsnR, false_or, iff_false]
              exact hts_ne.symm)⟩
      · refine ⟨rPow m hm1 + sPow m hm1, mem_fiberShortSet_iff.mpr (Or.inr (Or.inl rfl)),
          h_eq_short _ (mem_fiberShortSet_iff.mpr (Or.inr (Or.inl rfl)))
          (by simp only [PowerQuot.mem_add, mem_sPow_iff, htU, htnR, false_or, iff_false]
              exact hts_ne)
          (by simp [s, hsU])⟩
      · exact False.elim (hts_in.elim htU hsU)
    obtain ⟨F, hF, hFeq⟩ := hcore
    by_cases hL : lambdaFull m ∈ U
    · right; rw [mem_fiberLongSet_iff]; refine ⟨F, hF, PowerQuot.mem_ext_iff.mpr fun p ↦ ?_⟩
      rw [PowerQuot.mem_add, mem_lambdaFullPow_iff, hFeq p]
      exact ⟨by rintro (⟨hpU, _⟩ | rfl); exacts [hpU, hL],
        fun hpU ↦ by by_cases hpL : p = lambdaFull m; exacts [Or.inr hpL, Or.inl ⟨hpU, hpL⟩]⟩
    · left; suffices U = F from this ▸ hF
      exact PowerQuot.mem_ext_iff.mpr fun p ↦
        ⟨fun hpU ↦ (hFeq p).mpr ⟨hpU, fun h ↦ hL (h ▸ hpU)⟩, fun hpF ↦ ((hFeq p).mp hpF).1⟩
  · have hshort_eq : ∀ F ∈ fiberShortSet m hm1, kernelCongruence m (qPow m) F := by
      intro F hF α; rw [mem_fiberShortSet_iff] at hF
      rw [evalExtensionHom_qPow, realize_qTerm_eq_rTerm_add_tWord hm1 α]
      rcases hF with rfl | rfl | rfl
      · rw [evalExtensionHom_add, evalExtensionHom_rPow, evalExtensionHom_tPow]; rfl
      · rw [evalExtensionHom_add, evalExtensionHom_rPow, evalExtensionHom_sPow]
        exact (exchange_rTerm hm1 α).1.trans (exchange_rTerm hm1 α).2
      · rw [evalExtensionHom_add, evalExtensionHom_add, evalExtensionHom_rPow,
          evalExtensionHom_tPow, evalExtensionHom_sPow]
        exact (exchange_rTerm hm1 α).1
    intro hU
    rcases hU with hS | hL
    · exact hshort_eq U hS
    · obtain ⟨F, hF, rfl⟩ := mem_fiberLongSet_iff.mp hL
      intro α; rw [evalExtensionHom_add, ← hshort_eq F hF α, ← kPow_eq_lambdaFullPow,
        evalExtensionHom_qPow, evalExtensionHom_kPow]
      have hhat := satisfiesEquation_delta_varietyWInf hm
        (bundled (HatMirrorWordSemiring 2))
        (varietyW_le_varietyWInf (by omega : 2 ≤ 2) (subset_classHSP _ (Set.mem_singleton _)))
      have hsat := satisfiesEquation_qTerm_add_kTerm_of_delta hhat α
      rwa [realize_addTerm] at hsat

theorem card_fiber_eq_six {m : ℕ} (hm : 2 ≤ m) :
    (fiberShortSet m (by omega) ∪ fiberLongSet m (by omega)).card = 6 := by
  have hm1 : 1 ≤ m := by omega
  let t := PQuot.ofWord (tWord m hm1)
  let s := PQuot.ofWord (sWord m hm1)
  have ht_len : (tWord m hm1).length ≤ 4 :=
    length_mem_sSet_le_four (hm := hm1) (Finset.mem_insert_of_mem (tWord_mem_qSet hm1))
  have hs_len : (sWord m hm1).length ≤ 4 :=
    length_mem_sSet_le_four (hm := hm1) (Finset.mem_insert_self _ _)
  have htnR : t ∉ rPow m hm1 := by rw [ofWord_mem_rPow_iff ht_len]; exact tWord_notMem_rSet hm1
  have hsnR : s ∉ rPow m hm1 := by rw [ofWord_mem_rPow_iff hs_len]; exact sWord_notMem_rSet hm1
  have hts_ne : t ≠ s := fun h ↦ sWord_ne_tWord hm1 (PQuot.ofWord_inj_of_le_four ht_len h).symm
  have h12 : rPow m hm1 + tPow m hm1 ≠ rPow m hm1 + sPow m hm1 := fun h ↦
    htnR ((PowerQuot.mem_add.mp (h ▸ PowerQuot.mem_add.mpr
      (Or.inr (mem_tPow_iff.mpr rfl)))).resolve_right (by simp [t, s, hts_ne]))
  have h13 : rPow m hm1 + tPow m hm1 ≠ rPow m hm1 + tPow m hm1 + sPow m hm1 := fun h ↦
    hsnR ((PowerQuot.mem_add.mp (h.symm ▸ PowerQuot.mem_add.mpr
      (Or.inr (mem_sPow_iff.mpr rfl)))).resolve_right (by simp [s, t, hts_ne.symm]))
  have h23 : rPow m hm1 + sPow m hm1 ≠ rPow m hm1 + tPow m hm1 + sPow m hm1 := fun h ↦
    htnR ((PowerQuot.mem_add.mp (h.symm ▸ PowerQuot.mem_add.mpr
      (Or.inl (PowerQuot.mem_add.mpr (Or.inr (mem_tPow_iff.mpr rfl)))))).resolve_right
      (by simp [t, s, hts_ne]))
  have hcS : (fiberShortSet m hm1).card = 3 := by
    rw [fiberShortSet, Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hcL : (fiberLongSet m hm1).card = 3 := by
    rw [fiberLongSet, Finset.card_image_of_injOn, hcS]
    intro F₁ hF₁ F₂ hF₂ heq; refine PowerQuot.mem_ext_iff.mpr fun p ↦ ?_
    by_cases hpL : p = lambdaFull m
    · subst hpL
      exact iff_of_false (lambdaFull_notMem_of_mem_fiberShortSet hF₁)
        (lambdaFull_notMem_of_mem_fiberShortSet hF₂)
    · have hp1 : p ∈ F₁ + lambdaFullPow m ↔ p ∈ F₁ := by
        simp [PowerQuot.mem_add, hpL]
      have hp2 : p ∈ F₂ + lambdaFullPow m ↔ p ∈ F₂ := by
        simp [PowerQuot.mem_add, hpL]
      dsimp only at heq; rw [← hp1, ← hp2, heq]
  rw [Finset.card_union_of_disjoint (disjoint_fiberShortSet_fiberLongSet hm1), hcS, hcL]

private lemma exists_chain_crossing {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y : α, R x y ∧ P x ∧ ¬ P y := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail y z hy hs ih =>
    by_cases hyP : P y
    · exact ⟨y, z, hs, hyP, hb⟩
    · exact ih hyP

/-- **Lemma `ind:lem:crossing` (Crossing step extraction)**: if `Q_m` and `Q_m + K_m` are
identified by `Theta_{k, Z_m}` (`m ≥ 2`), then a single Mal'cev polynomial step from
`Theta_{k, Z_m}` connects `U ∈ F_m` to `V ∈ F_m + λ_{Z_m}`. -/
theorem exists_crossing_of_localCongruence {k m : ℕ} (hm : 2 ≤ m)
    (h : localCongruence k (ZVar m) (qPow m) (qPow m + kPow m)) :
    ∃ U ∈ fiberShortSet m (by omega), ∃ V ∈ fiberLongSet m (by omega),
      Congruence.MalcevStep addIdempSemiring (localGenRel k (ZVar m)) U V := by
  have hm1 : 1 ≤ m := by omega
  rw [localCongruence_eq_conGen, Congruence.conGen_iff_reflTransGen_malcevStep] at h
  have hnot : qPow m + kPow m ∉ fiberShortSet m hm1 :=
    Finset.disjoint_right.mp (disjoint_fiberShortSet_fiberLongSet hm1)
      (qPow_add_kPow_mem_fiberLongSet hm1)
  obtain ⟨U, V, hUV, hUS, hVnot⟩ := exists_chain_crossing h (qPow_mem_fiberShortSet hm1) hnot
  have hUV_local : localCongruence k (ZVar m) U V := by
    rw [localCongruence_eq_conGen, Congruence.conGen_iff_reflTransGen_malcevStep]
    exact Relation.ReflTransGen.single hUV
  have hqU : kernelCongruence m (qPow m) U := (kernelCongruence_qPow_iff hm).mpr (Or.inl hUS)
  have hqV : kernelCongruence m (qPow m) V :=
    (kernelCongruence m).trans hqU (localCongruence_le_kernelCongruence k m hUV_local)
  exact ⟨U, hUS, V, ((kernelCongruence_qPow_iff hm).mp hqV).resolve_left hVnot, hUV⟩

end SixElementKernel

end Papers.arxiv_2610_23478
