module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27203.ContinuumChainTheory

/-!
# Normal Forms for Terms in the Continuum-Chain Theory (Remark 3.5)

Normalizes arbitrary `n`-variable terms of `JmtLang` into finite joins of unary Łukasiewicz
operators applied to variables (`termOfVec (normVec D t)`), proves syntactic equivalence over
`axiomsWithLower D` (`derives_normVec`), and defines the lower-set projection `lowerOfTheory`.
-/

public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2603_27203

section ChainNorm

lemma subst_var {m n : ℕ} (x : Fin m) (σ : Fin m → JmtLang.Term (Fin n)) :
    (Term.var x).subst σ = σ x :=
  rfl

lemma subst_func_zero {m n : ℕ} {f : JmtSym 0} (ts : Fin 0 → JmtLang.Term (Fin m))
    (σ : Fin m → JmtLang.Term (Fin n)) :
    (Term.func f ts).subst σ = Term.func f Fin.elim0 := by
  dsimp [Term.subst]
  congr
  funext i
  exact Fin.elim0 i

lemma subst_func_one {m n : ℕ} {f : JmtSym 1} (ts : Fin 1 → JmtLang.Term (Fin m))
    (σ : Fin m → JmtLang.Term (Fin n)) :
    (Term.func f ts).subst σ = Term.func f ![(ts 0).subst σ] := by
  dsimp [Term.subst]
  congr
  funext i
  fin_cases i
  rfl

lemma subst_func_two {m n : ℕ} {f : JmtSym 2} (ts : Fin 2 → JmtLang.Term (Fin m))
    (σ : Fin m → JmtLang.Term (Fin n)) :
    (Term.func f ts).subst σ = Term.func f ![(ts 0).subst σ, (ts 1).subst σ] := by
  dsimp [Term.subst]
  congr
  funext i
  fin_cases i <;> rfl

lemma subst_var_self {n : ℕ} (t : JmtLang.Term (Fin n)) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp [Term.subst, ih]

lemma derives_of_mem_eq {E : Set JmtLang.FinEquation} {n : ℕ}
    {s t : JmtLang.Term (Fin n)} (h : (⟨n, s, t⟩ : JmtLang.FinEquation) ∈ E) :
    @Derives JmtLang E (Fin n) s t := by
  have h0 := Derives.of_mem (L := JmtLang) (E := E) h Term.var
  rwa [subst_var_self, subst_var_self] at h0

/-- Instantiate an axiom `JmtAxiom ⟨m, s, t⟩` along `σ` with syntactic normalization. -/
lemma jmt_ax_inst {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {m n : ℕ}
    {s t : JmtLang.Term (Fin m)} (h : JmtAxiom ⟨m, s, t⟩)
    (σ : Fin m → JmtLang.Term (Fin n))
    {s' t' : JmtLang.Term (Fin n)}
    (hs : s.subst σ = s' := by
      simp only [jmtZero_def, jmtMul_def, jmtJoin_def,
        subst_func_zero, subst_func_one, subst_func_two, subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Function.comp_apply, Matrix.vecHead, Matrix.vecTail])
    (ht : t.subst σ = t' := by
      simp only [jmtZero_def, jmtMul_def, jmtJoin_def,
        subst_func_zero, subst_func_one, subst_func_two, subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Function.comp_apply, Matrix.vecHead, Matrix.vecTail]) :
    @Derives JmtLang E (Fin n) s' t' := by
  rw [← hs, ← ht]
  exact Derives.of_mem (L := JmtLang) (E := E) (hE h) σ

lemma derives_join_zero_left {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ}
    (t : JmtLang.Term (Fin n)) :
    @Derives JmtLang E (Fin n) (jmtJoin jmtZero t) t := by
  have hcomm : @Derives JmtLang E (Fin n) (jmtJoin jmtZero t) (jmtJoin t jmtZero) :=
    jmt_ax_inst hE JmtAxiom.join_comm ![jmtZero, t]
  have hzero : @Derives JmtLang E (Fin n) (jmtJoin t jmtZero) t :=
    jmt_ax_inst hE JmtAxiom.join_zero ![t]
  exact hcomm.trans hzero

/-- Lower set of rationals `q : RatUnit` for which `f_q(x₀) ≈ 0` belongs to an equational
extension `Θ : EqTheoryExt jmtTheory`. -/
def lowerOfTheory (Θ : EqTheoryExt jmtTheory) : LowerSet RatUnit where
  carrier := {q : RatUnit | mulZeroEq q ∈ Θ.val}
  lower' := fun q p hqp hq ↦ by
    simp only [Set.mem_ofPred_eq] at hq ⊢
    have hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ (Θ.val : Set JmtLang.FinEquation) :=
      fun _ h ↦ Θ.le_val (by rw [jmtTheory_def]; exact EqTheory.subset_closure _ h)
    have hmono : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (jmtJoin (jmtMul p (Term.var 0)) (jmtMul q (Term.var 0))) (jmtMul q (Term.var 0)) :=
      jmt_ax_inst hbase (JmtAxiom.mul_mono hqp) ![Term.var 0]
    have hfq : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (jmtMul q (Term.var 0)) jmtZero :=
      derives_of_mem_eq (show (⟨1, jmtMul q (Term.var 0), jmtZero⟩ : JmtLang.FinEquation) ∈
        (Θ.val : Set JmtLang.FinEquation) from hq)
    have h0 : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (jmtJoin (jmtMul p (Term.var 0)) jmtZero) (jmtMul p (Term.var 0)) :=
      jmt_ax_inst hbase JmtAxiom.join_zero ![jmtMul p (Term.var 0)]
    have hstep : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (jmtMul p (Term.var 0)) (jmtJoin (jmtMul p (Term.var 0)) (jmtMul q (Term.var 0))) :=
      h0.symm.trans (Derives.func (L := JmtLang) JmtSym.join fun
        | 0 => Derives.refl _
        | 1 => hfq.symm)
    have hder : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (jmtMul p (Term.var 0)) jmtZero :=
      hstep.trans (hmono.trans hfq)
    exact Θ.val.derives_mem hder

theorem lowerOfTheory_def (Θ : EqTheoryExt jmtTheory) :
    (lowerOfTheory Θ : Set RatUnit) = {q : RatUnit | mulZeroEq q ∈ Θ.val} := by
  rfl

@[simp]
theorem mem_lowerOfTheory_iff (Θ : EqTheoryExt jmtTheory) (q : RatUnit) :
    q ∈ lowerOfTheory Θ ↔ mulZeroEq q ∈ Θ.val := by
  rfl

/-- Single variable-coefficient term `0` (for `⊥`) or `f_q(x_j)` (for `some q`). -/
@[expose] def termOfCoeff {n : ℕ} (j : Fin n) : WithBot RatUnit → JmtLang.Term (Fin n) :=
  WithBot.recBotCoe jmtZero fun q ↦ jmtMul q (Term.var j)

@[simp]
theorem termOfCoeff_bot {n : ℕ} (j : Fin n) : termOfCoeff j ⊥ = jmtZero :=
  rfl

@[simp]
theorem termOfCoeff_coe {n : ℕ} (j : Fin n) (q : RatUnit) :
    termOfCoeff j (q : WithBot RatUnit) = jmtMul q (Term.var j) :=
  rfl

theorem termOfCoeff_def {n : ℕ} (j : Fin n) :
    termOfCoeff j = WithBot.recBotCoe jmtZero fun q ↦ jmtMul q (Term.var j) :=
  rfl

/-- Right-associated join of a list of terms (`[]` = `0`). -/
@[expose] def joinTerms {n : ℕ} : List (JmtLang.Term (Fin n)) → JmtLang.Term (Fin n)
  | [] => jmtZero
  | t :: ts => jmtJoin t (joinTerms ts)

@[simp]
theorem joinTerms_nil {n : ℕ} : joinTerms ([] : List (JmtLang.Term (Fin n))) = jmtZero :=
  rfl

@[simp]
theorem joinTerms_cons {n : ℕ} (t : JmtLang.Term (Fin n))
    (ts : List (JmtLang.Term (Fin n))) :
    joinTerms (t :: ts) = jmtJoin t (joinTerms ts) :=
  rfl

theorem joinTerms_def {n : ℕ} :
    (@joinTerms n) = fun
      | [] => jmtZero
      | t :: ts => jmtJoin t (joinTerms ts) := by
  funext l
  cases l <;> rfl

/-- Normal-form term corresponding to a coefficient vector `w : Fin n → WithBot RatUnit`. -/
@[expose] def termOfVec {n : ℕ} (w : Fin n → WithBot RatUnit) : JmtLang.Term (Fin n) :=
  joinTerms ((List.finRange n).map fun j ↦ termOfCoeff j (w j))

theorem termOfVec_def {n : ℕ} (w : Fin n → WithBot RatUnit) :
    termOfVec w = joinTerms ((List.finRange n).map fun j ↦ termOfCoeff j (w j)) :=
  rfl

private lemma derives_join_four {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ}
    (a x b y : JmtLang.Term (Fin n)) :
    @Derives JmtLang E (Fin n)
      (jmtJoin (jmtJoin a x) (jmtJoin b y)) (jmtJoin (jmtJoin a b) (jmtJoin x y)) := by
  have h1 : @Derives JmtLang E (Fin n)
      (jmtJoin (jmtJoin a x) (jmtJoin b y)) (jmtJoin a (jmtJoin x (jmtJoin b y))) :=
    jmt_ax_inst hE JmtAxiom.join_assoc ![a, x, jmtJoin b y]
  have h2 : @Derives JmtLang E (Fin n)
      (jmtJoin x (jmtJoin b y)) (jmtJoin (jmtJoin x b) y) :=
    (jmt_ax_inst hE JmtAxiom.join_assoc ![x, b, y]).symm
  have h3 : @Derives JmtLang E (Fin n)
      (jmtJoin (jmtJoin x b) y) (jmtJoin (jmtJoin b x) y) :=
    Derives.func (L := JmtLang) JmtSym.join fun
      | 0 => jmt_ax_inst hE JmtAxiom.join_comm ![x, b]
      | 1 => Derives.refl _
  have h4 : @Derives JmtLang E (Fin n)
      (jmtJoin (jmtJoin b x) y) (jmtJoin b (jmtJoin x y)) :=
    jmt_ax_inst hE JmtAxiom.join_assoc ![b, x, y]
  have hmid : @Derives JmtLang E (Fin n)
      (jmtJoin a (jmtJoin x (jmtJoin b y))) (jmtJoin a (jmtJoin b (jmtJoin x y))) :=
    Derives.func (L := JmtLang) JmtSym.join fun
      | 0 => Derives.refl _
      | 1 => h2.trans (h3.trans h4)
  have h5 : @Derives JmtLang E (Fin n)
      (jmtJoin a (jmtJoin b (jmtJoin x y))) (jmtJoin (jmtJoin a b) (jmtJoin x y)) :=
    (jmt_ax_inst hE JmtAxiom.join_assoc ![a, b, jmtJoin x y]).symm
  exact h1.trans (hmid.trans h5)

lemma derives_joinTerms_mul {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ} (q : RatUnit)
    (l : List (JmtLang.Term (Fin n))) :
    @Derives JmtLang E (Fin n)
      (jmtMul q (joinTerms l)) (joinTerms (l.map (jmtMul q))) := by
  induction l with
  | nil =>
    simp only [joinTerms_nil, List.map_nil]
    exact jmt_ax_inst hE (JmtAxiom.mul_zero q) Fin.elim0
  | cons t ts ih =>
    simp only [joinTerms_cons, List.map_cons]
    have hdist : @Derives JmtLang E (Fin n)
        (jmtMul q (jmtJoin t (joinTerms ts)))
        (jmtJoin (jmtMul q t) (jmtMul q (joinTerms ts))) :=
      jmt_ax_inst hE (JmtAxiom.mul_join q) ![t, joinTerms ts]
    refine hdist.trans (Derives.func (L := JmtLang) JmtSym.join fun
      | 0 => Derives.refl _
      | 1 => ih)

lemma derives_joinTerms_zipWith {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ} :
    ∀ {l₁ l₂ : List (JmtLang.Term (Fin n))}, l₁.length = l₂.length →
      @Derives JmtLang E (Fin n)
        (jmtJoin (joinTerms l₁) (joinTerms l₂))
        (joinTerms (List.zipWith jmtJoin l₁ l₂))
  | [], [], _ => by
    simp only [joinTerms_nil, List.zipWith_nil_left]
    exact jmt_ax_inst hE JmtAxiom.join_zero ![jmtZero]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [joinTerms_cons, List.zipWith_cons_cons]
    have hfour := derives_join_four hE a (joinTerms as) b (joinTerms bs)
    refine hfour.trans (Derives.func (L := JmtLang) JmtSym.join fun
      | 0 => Derives.refl _
      | 1 => derives_joinTerms_zipWith hE hlen)

lemma derives_joinTerms_map_congr {E : Set JmtLang.FinEquation} {α : Type*} {n : ℕ}
    {f g : α → JmtLang.Term (Fin n)} (L : List α)
    (h : ∀ x ∈ L, @Derives JmtLang E (Fin n) (f x) (g x)) :
    @Derives JmtLang E (Fin n) (joinTerms (L.map f)) (joinTerms (L.map g)) := by
  induction L with
  | nil => exact Derives.refl _
  | cons a rest ih =>
    simp only [List.map_cons, joinTerms_cons]
    refine Derives.func (L := JmtLang) JmtSym.join fun
      | 0 => h a List.mem_cons_self
      | 1 => ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

lemma derives_joinTerms_zeros {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {α : Type*} {n : ℕ}
    (L : List α) :
    @Derives JmtLang E (Fin n) (joinTerms (L.map fun _ ↦ jmtZero)) jmtZero := by
  induction L with
  | nil => exact Derives.refl _
  | cons _ rest ih =>
    simp only [List.map_cons, joinTerms_cons]
    have hstep : @Derives JmtLang E (Fin n)
        (jmtJoin jmtZero (joinTerms (rest.map fun _ ↦ jmtZero)))
        (jmtJoin jmtZero jmtZero) :=
      Derives.func (L := JmtLang) JmtSym.join fun
        | 0 => Derives.refl _
        | 1 => ih
    exact hstep.trans (jmt_ax_inst hE JmtAxiom.join_zero ![jmtZero])

lemma derives_mul_termOfCoeff {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ}
    (q : RatUnit) (j : Fin n) (a : WithBot RatUnit) :
    @Derives JmtLang E (Fin n)
      (jmtMul q (termOfCoeff j a)) (termOfCoeff j (lukMul (q : WithBot RatUnit) a)) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    rw [termOfCoeff_bot, lukMul_bot_right, termOfCoeff_bot]
    exact jmt_ax_inst hE (JmtAxiom.mul_zero q) Fin.elim0
  | coe r =>
    rw [termOfCoeff_coe, lukMul_coe_coe]
    by_cases hqr : 1 ≤ q.1 + r.1
    · rw [dite_eq_left hqr, termOfCoeff_coe]
      exact jmt_ax_inst hE (JmtAxiom.mul_comp_ge hqr) ![Term.var j]
    · rw [dite_eq_right hqr, termOfCoeff_bot]
      exact jmt_ax_inst hE (JmtAxiom.mul_comp_lt (lt_of_not_ge hqr)) ![Term.var j]

lemma derives_join_termOfCoeff {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ}
    (j : Fin n) (a b : WithBot RatUnit) :
    @Derives JmtLang E (Fin n)
      (jmtJoin (termOfCoeff j a) (termOfCoeff j b)) (termOfCoeff j (max a b)) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    rw [termOfCoeff_bot, max_eq_right bot_le]
    exact derives_join_zero_left hE _
  | coe p =>
    cases b using WithBot.recBotCoe with
    | bot =>
      rw [termOfCoeff_bot, max_eq_left bot_le]
      exact jmt_ax_inst hE JmtAxiom.join_zero ![termOfCoeff j (p : WithBot RatUnit)]
    | coe q =>
      rw [termOfCoeff_coe, termOfCoeff_coe]
      rcases le_total p q with hpq | hqp
      · have hpq' : (p : WithBot RatUnit) ≤ (q : WithBot RatUnit) :=
          WithBot.coe_le_coe.mpr hpq
        rw [max_eq_right hpq', termOfCoeff_coe]
        exact jmt_ax_inst hE (JmtAxiom.mul_mono hpq) ![Term.var j]
      · have hqp' : (q : WithBot RatUnit) ≤ (p : WithBot RatUnit) :=
          WithBot.coe_le_coe.mpr hqp
        rw [max_eq_left hqp', termOfCoeff_coe]
        have hcomm : @Derives JmtLang E (Fin n)
            (jmtJoin (jmtMul p (Term.var j)) (jmtMul q (Term.var j)))
            (jmtJoin (jmtMul q (Term.var j)) (jmtMul p (Term.var j))) :=
          jmt_ax_inst hE JmtAxiom.join_comm ![jmtMul p (Term.var j), jmtMul q (Term.var j)]
        exact hcomm.trans (jmt_ax_inst hE (JmtAxiom.mul_mono hqp) ![Term.var j])

/-- Unmasked normal-form coefficient vector of a term `t : JmtLang.Term (Fin n)`. -/
@[expose] noncomputable def rawNormVec {n : ℕ} (t : JmtLang.Term (Fin n)) :
    Fin n → WithBot RatUnit :=
  @FirstOrder.Language.Term.rec JmtLang (Fin n) (fun _ ↦ Fin n → WithBot RatUnit)
    (fun i j ↦ if j = i then (ratUnitOne : WithBot RatUnit) else ⊥)
    (fun {k} f _ ih ↦
      match f with
      | .zero => fun _ ↦ ⊥
      | .mul q => fun j ↦ lukMul (q : WithBot RatUnit) (ih 0 j)
      | .join => fun j ↦ max (ih 0 j) (ih 1 j))
    t

@[simp]
theorem rawNormVec_var {n : ℕ} (i j : Fin n) :
    rawNormVec (Term.var i : JmtLang.Term (Fin n)) j =
      if j = i then (ratUnitOne : WithBot RatUnit) else ⊥ :=
  rfl

@[simp]
theorem rawNormVec_zero {n : ℕ} (j : Fin n) :
    rawNormVec (jmtZero : JmtLang.Term (Fin n)) j = ⊥ :=
  rfl

@[simp]
theorem rawNormVec_mul {n : ℕ} (q : RatUnit) (s : JmtLang.Term (Fin n)) (j : Fin n) :
    rawNormVec (jmtMul q s) j = lukMul (q : WithBot RatUnit) (rawNormVec s j) :=
  rfl

@[simp]
theorem rawNormVec_join {n : ℕ} (s t : JmtLang.Term (Fin n)) (j : Fin n) :
    rawNormVec (jmtJoin s t) j = max (rawNormVec s j) (rawNormVec t j) :=
  rfl

private lemma derives_joinTerms_single_notMem {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ} (i : Fin n)
    (L : List (Fin n)) (hi : i ∉ L) :
    @Derives JmtLang E (Fin n)
      jmtZero
      (joinTerms (L.map fun j ↦
        termOfCoeff j (if j = i then (ratUnitOne : WithBot RatUnit) else ⊥))) := by
  have hcongr : @Derives JmtLang E (Fin n)
      (joinTerms (L.map fun _ ↦ jmtZero))
      (joinTerms (L.map fun j ↦
        termOfCoeff j (if j = i then (ratUnitOne : WithBot RatUnit) else ⊥))) := by
    refine derives_joinTerms_map_congr L fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [ite_eq_right hji, termOfCoeff_bot]
    exact Derives.refl _
  exact (derives_joinTerms_zeros hE L).symm.trans hcongr

private lemma derives_joinTerms_single_mem {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ} (i : Fin n) :
    ∀ L : List (Fin n), L.Nodup → i ∈ L →
      @Derives JmtLang E (Fin n)
        (Term.var i)
        (joinTerms (L.map fun j ↦
          termOfCoeff j (if j = i then (ratUnitOne : WithBot RatUnit) else ⊥)))
  | [], _, h => nomatch h
  | a :: rest, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, joinTerms_cons]
    by_cases hai : a = i
    · subst hai
      rw [ite_eq_left rfl, termOfCoeff_coe]
      have hone : @Derives JmtLang E (Fin n) (Term.var a) (jmtMul ratUnitOne (Term.var a)) :=
        (jmt_ax_inst hE JmtAxiom.mul_one ![Term.var a]).symm
      have hzero : @Derives JmtLang E (Fin n) (jmtMul ratUnitOne (Term.var a))
          (jmtJoin (jmtMul ratUnitOne (Term.var a)) jmtZero) :=
        (jmt_ax_inst hE JmtAxiom.join_zero ![jmtMul ratUnitOne (Term.var a)]).symm
      have hrest := derives_joinTerms_single_notMem hE a rest hnd.1
      refine hone.trans (hzero.trans (Derives.func (L := JmtLang) JmtSym.join fun
        | 0 => Derives.refl _
        | 1 => hrest))
    · have hi_rest : i ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact (hai rfl).elim
        · exact hr
      rw [ite_eq_right hai, termOfCoeff_bot]
      have hleft : @Derives JmtLang E (Fin n) (Term.var i) (jmtJoin jmtZero (Term.var i)) :=
        (derives_join_zero_left hE (Term.var i)).symm
      refine hleft.trans (Derives.func (L := JmtLang) JmtSym.join fun
        | 0 => Derives.refl _
        | 1 => derives_joinTerms_single_mem hE i rest hnd.2 hi_rest)

private lemma list_zipWith_map {α β γ δ : Type*} (f : β → γ → δ) (g : α → β) (h : α → γ)
    (L : List α) :
    List.zipWith f (L.map g) (L.map h) = L.map (fun x ↦ f (g x) (h x)) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-- Every term `t` derives its unmasked vector normal form `termOfVec (rawNormVec t)` from
`JmtAxiom`. -/
theorem derives_rawNormVec {E : Set JmtLang.FinEquation}
    (hE : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ E) {n : ℕ}
    (t : JmtLang.Term (Fin n)) :
    @Derives JmtLang E (Fin n) t (termOfVec (rawNormVec t)) := by
  induction t with
  | var i =>
    rw [termOfVec_def]
    exact derives_joinTerms_single_mem hE i (List.finRange n) (List.nodup_finRange n)
      (List.mem_finRange i)
  | @func k f ts ih =>
    cases f with
    | zero =>
      have hts : ts = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hts
      rw [termOfVec_def]
      refine (derives_joinTerms_zeros hE (List.finRange n)).symm.trans ?_
      exact derives_joinTerms_map_congr (List.finRange n) fun j _ ↦ by
        rw [rawNormVec_zero, termOfCoeff_bot]
        exact Derives.refl _
    | mul q =>
      have hts : ts = ![ts 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hts]
      have hcongr : @Derives JmtLang E (Fin n)
          (jmtMul q (ts 0)) (jmtMul q (termOfVec (rawNormVec (ts 0)))) :=
        Derives.func (L := JmtLang) (JmtSym.mul q) fun i ↦ by fin_cases i; exact ih 0
      refine hcongr.trans ?_
      rw [termOfVec_def, termOfVec_def]
      have hmul := derives_joinTerms_mul hE q
        ((List.finRange n).map fun j ↦ termOfCoeff j (rawNormVec (ts 0) j))
      rw [List.map_map] at hmul
      refine hmul.trans (derives_joinTerms_map_congr (List.finRange n) fun j _ ↦ ?_)
      rw [Function.comp_apply, rawNormVec_mul]
      exact derives_mul_termOfCoeff hE q j (rawNormVec (ts 0) j)
    | join =>
      have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hts]
      have hcongr : @Derives JmtLang E (Fin n)
          (jmtJoin (ts 0) (ts 1))
          (jmtJoin (termOfVec (rawNormVec (ts 0))) (termOfVec (rawNormVec (ts 1)))) :=
        Derives.func (L := JmtLang) JmtSym.join fun
          | 0 => ih 0
          | 1 => ih 1
      refine hcongr.trans ?_
      rw [termOfVec_def, termOfVec_def, termOfVec_def]
      have hzip := derives_joinTerms_zipWith hE (l₁ := (List.finRange n).map fun j ↦
          termOfCoeff j (rawNormVec (ts 0) j))
        (l₂ := (List.finRange n).map fun j ↦ termOfCoeff j (rawNormVec (ts 1) j))
        (by simp)
      rw [list_zipWith_map] at hzip
      refine hzip.trans (derives_joinTerms_map_congr (List.finRange n) fun j _ ↦ ?_)
      rw [rawNormVec_join]
      exact derives_join_termOfCoeff hE j (rawNormVec (ts 0) j) (rawNormVec (ts 1) j)

/-- Zero out coefficients belonging to the lower set `D`. -/
@[expose] noncomputable def maskDownSet (D : LowerSet RatUnit) :
    WithBot RatUnit → WithBot RatUnit :=
  WithBot.recBotCoe ⊥ fun q ↦ by
    classical
    exact if q ∈ D then ⊥ else (q : WithBot RatUnit)

@[simp]
theorem maskDownSet_bot (D : LowerSet RatUnit) : maskDownSet D ⊥ = ⊥ :=
  rfl

theorem maskDownSet_coe_mem {D : LowerSet RatUnit} {q : RatUnit} (hq : q ∈ D) :
    maskDownSet D (q : WithBot RatUnit) = ⊥ := by
  classical
  exact ite_eq_left hq

theorem maskDownSet_coe_notMem {D : LowerSet RatUnit} {q : RatUnit} (hq : q ∉ D) :
    maskDownSet D (q : WithBot RatUnit) = (q : WithBot RatUnit) := by
  classical
  exact ite_eq_right hq

/-- Normal-form coefficient vector over `axiomsWithLower D`. -/
@[expose] noncomputable def normVec (D : LowerSet RatUnit) {n : ℕ}
    (t : JmtLang.Term (Fin n)) (j : Fin n) : WithBot RatUnit :=
  maskDownSet D (rawNormVec t j)

theorem normVec_def (D : LowerSet RatUnit) {n : ℕ} (t : JmtLang.Term (Fin n))
    (j : Fin n) :
    normVec D t j = maskDownSet D (rawNormVec t j) :=
  rfl

private lemma derives_termOfCoeff_maskDownSet (D : LowerSet RatUnit) {n : ℕ}
    (j : Fin n) (a : WithBot RatUnit) :
    @Derives JmtLang (axiomsWithLower D) (Fin n)
      (termOfCoeff j a) (termOfCoeff j (maskDownSet D a)) := by
  cases a using WithBot.recBotCoe with
  | bot => exact Derives.refl _
  | coe q =>
    by_cases hq : q ∈ D
    · rw [maskDownSet_coe_mem hq, termOfCoeff_coe, termOfCoeff_bot]
      simpa only [mulZeroEq_def, jmtMul_def, jmtZero_def, subst_func_zero, subst_func_one,
        subst_var, Matrix.cons_val_zero] using
        Derives.of_mem (L := JmtLang) (E := axiomsWithLower D) (Or.inr ⟨q, hq, rfl⟩)
          ![Term.var j]
    · rw [maskDownSet_coe_notMem hq]
      exact Derives.refl _

/-- Every term `t : JmtLang.Term (Fin n)` derives `termOfVec (normVec D t)` from
`axiomsWithLower D`. -/
theorem derives_normVec (D : LowerSet RatUnit) {n : ℕ} (t : JmtLang.Term (Fin n)) :
    @Derives JmtLang (axiomsWithLower D) (Fin n) t (termOfVec (normVec D t)) := by
  have hraw := derives_rawNormVec (E := axiomsWithLower D) Set.subset_union_left t
  refine hraw.trans ?_
  rw [termOfVec_def, termOfVec_def]
  exact derives_joinTerms_map_congr (List.finRange n) fun j _ ↦
    derives_termOfCoeff_maskDownSet D j (rawNormVec t j)

attribute [local instance] downChainStruct

lemma realize_joinTerms {D : LowerSet RatUnit} {n : ℕ} (v : Fin n → DownChain D)
    (l : List (JmtLang.Term (Fin n))) :
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (joinTerms l) =
      l.foldr (fun t acc ↦
        max (@Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v t) acc) ⊥ := by
  induction l with
  | nil =>
    rw [joinTerms_nil, realize_jmtZero, List.foldr_nil]
  | cons t ts ih =>
    rw [joinTerms_cons, realize_jmtJoin, ih, List.foldr_cons]

lemma realize_termOfCoeff {D : LowerSet RatUnit} {n : ℕ} (v : Fin n → DownChain D)
    (j : Fin n) (a : WithBot RatUnit) :
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (termOfCoeff j a) =
      projDownChain D (lukMul a (liftDownChain (v j))) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    rw [termOfCoeff_bot, realize_jmtZero, lukMul_bot_left, projDownChain_bot]
  | coe q =>
    rw [termOfCoeff_coe, realize_jmtMul, downMul_def]
    rfl

lemma foldr_max_le_iff {α β : Type*} [LinearOrder β] [OrderBot β] (f : α → β)
    (L : List α) (y : β) :
    L.foldr (fun x acc ↦ max (f x) acc) ⊥ ≤ y ↔ ∀ x ∈ L, f x ≤ y := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

lemma le_foldr_max_of_mem {α β : Type*} [LinearOrder β] [OrderBot β] (f : α → β)
    {L : List α} {x : α} (hx : x ∈ L) :
    f x ≤ L.foldr (fun z acc ↦ max (f z) acc) ⊥ := by
  induction L with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

lemma exists_mem_eq_foldr_max {α β : Type*} [LinearOrder β] [OrderBot β] (f : α → β)
    {L : List α} (hpos : ⊥ < L.foldr (fun x acc ↦ max (f x) acc) ⊥) :
    ∃ x ∈ L, f x = L.foldr (fun z acc ↦ max (f z) acc) ⊥ := by
  induction L with
  | nil => exact (lt_irrefl (⊥ : β) hpos).elim
  | cons a rest ih =>
    simp only [List.foldr_cons] at hpos ⊢
    rcases max_choice (f a) (rest.foldr (fun z acc ↦ max (f z) acc) ⊥) with hmax | hmax
    · exact ⟨a, List.mem_cons_self, hmax.symm⟩
    · rw [hmax] at hpos ⊢
      obtain ⟨x, hx, hfx⟩ := ih hpos
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

end ChainNorm

end Papers.arxiv_2603_27203
