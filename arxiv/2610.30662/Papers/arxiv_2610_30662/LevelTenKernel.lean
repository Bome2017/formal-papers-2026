module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30662.Automata

/-!
# Non-Indexed Binary Tree Kernel for the Level-10 Certificate

This module provides a non-indexed binary tree representation `BinTree` and the first four-step
checkpoint (`binStep_0_4`) for evaluating the level-10 recursion of Section 5
(`\ref{thm:aleshin-nonramanujan}`) of Kharlampovich and Vdovina (`arXiv:2610.30662`).
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

/-- Non-indexed binary tree used for kernel evaluation of the level-10 recursion without
dependent-index reduction overhead. -/
inductive BinTree
  | leaf : Int → BinTree
  | node : BinTree → BinTree → BinTree

namespace BinTree

/-- Entrywise addition of two binary trees. -/
def add : BinTree → BinTree → BinTree
  | .leaf x, .leaf y => .leaf (x + y)
  | .node L₁ R₁, .node L₂ R₂ => .node (L₁.add L₂) (R₁.add R₂)
  | t, _ => t

/-- Entrywise subtraction of two binary trees. -/
def sub : BinTree → BinTree → BinTree
  | .leaf x, .leaf y => .leaf (x - y)
  | .node L₁ R₁, .node L₂ R₂ => .node (L₁.sub L₂) (R₁.sub R₂)
  | t, _ => t

/-- Entrywise scalar multiplication of a binary tree. -/
def smul (c : Int) : BinTree → BinTree
  | .leaf x => .leaf (c * x)
  | .node L R => .node (L.smul c) (R.smul c)

/-- Sum of all leaf integers in a binary tree. -/
def sum : BinTree → Int
  | .leaf x => x
  | .node L R => L.sum + R.sum

/-- Entrywise inner product of two binary trees. -/
def dot : BinTree → BinTree → Int
  | .leaf x, .leaf y => x * y
  | .node L₁ R₁, .node L₂ R₂ => L₁.dot L₂ + R₁.dot R₂
  | _, _ => 0

/-- Forward Aleshin generator action $P_s$ on a binary tree. -/
def actFwd : AutomatonState → BinTree → BinTree
  | _, .leaf x => .leaf x
  | .a, .node L R => .node (R.actFwd .c) (L.actFwd .b)
  | .b, .node L R => .node (R.actFwd .b) (L.actFwd .c)
  | .c, .node L R => .node (L.actFwd .a) (R.actFwd .a)

/-- Inverse Aleshin generator action $P_s^{\mathsf{T}}$ on a binary tree. -/
def actInv : AutomatonState → BinTree → BinTree
  | _, .leaf x => .leaf x
  | .a, .node L R => .node (R.actInv .b) (L.actInv .c)
  | .b, .node L R => .node (R.actInv .c) (L.actInv .b)
  | .c, .node L R => .node (L.actInv .a) (R.actInv .a)

/-- Undirected Aleshin adjacency action $K_{10}$ on a binary tree. -/
def applyK (t : BinTree) : BinTree :=
  BinTree.add (BinTree.add (BinTree.add (t.actInv .a) (t.actInv .b)) (t.actInv .c))
    (BinTree.add (BinTree.add (t.actFwd .a) (t.actFwd .b)) (t.actFwd .c))

/-- Strict normalizer forcing every node and integer leaf to constructor WHNF. -/
def force : BinTree → BinTree
  | .leaf (Int.ofNat n) => .leaf (Int.ofNat n)
  | .leaf (Int.negSucc n) => .leaf (Int.negSucc n)
  | .node L R =>
    match L.force, R.force with
    | L', R' =>
      match L', R' with
      | .leaf a, .leaf b => .node (.leaf a) (.leaf b)
      | .node LL LR, .node RL RR => .node (.node LL LR) (.node RL RR)
      | .leaf a, .node RL RR => .node (.leaf a) (.node RL RR)
      | .node LL LR, .leaf b => .node (.node LL LR) (.leaf b)

theorem force_eq (t : BinTree) : t.force = t := by
  induction t with
  | leaf x => cases x <;> rfl
  | node L R ihL ihR =>
    simp only [BinTree.force, ihL, ihR]
    cases L <;> cases R <;> rfl

@[simp] theorem add_leaf (x y : Int) : add (.leaf x) (.leaf y) = .leaf (x + y) := rfl
@[simp] theorem add_node (L₁ R₁ L₂ R₂ : BinTree) :
    add (.node L₁ R₁) (.node L₂ R₂) = .node (L₁.add L₂) (R₁.add R₂) := rfl

@[simp] theorem sub_leaf (x y : Int) : sub (.leaf x) (.leaf y) = .leaf (x - y) := rfl
@[simp] theorem sub_node (L₁ R₁ L₂ R₂ : BinTree) :
    sub (.node L₁ R₁) (.node L₂ R₂) = .node (L₁.sub L₂) (R₁.sub R₂) := rfl

@[simp] theorem smul_leaf (c x : Int) : smul c (.leaf x) = .leaf (c * x) := rfl
@[simp] theorem smul_node (c : Int) (L R : BinTree) :
    smul c (.node L R) = .node (L.smul c) (R.smul c) := rfl

@[simp] theorem sum_leaf (x : Int) : sum (.leaf x) = x := rfl
@[simp] theorem sum_node (L R : BinTree) : sum (.node L R) = L.sum + R.sum := rfl

@[simp] theorem dot_leaf (x y : Int) : dot (.leaf x) (.leaf y) = x * y := rfl
@[simp] theorem dot_node (L₁ R₁ L₂ R₂ : BinTree) :
    dot (.node L₁ R₁) (.node L₂ R₂) = L₁.dot L₂ + R₁.dot R₂ := rfl

@[simp] theorem actFwd_leaf (s : AutomatonState) (x : Int) : actFwd s (.leaf x) = .leaf x := rfl
@[simp] theorem actFwd_a_node (L R : BinTree) :
    actFwd .a (.node L R) = .node (R.actFwd .c) (L.actFwd .b) := rfl
@[simp] theorem actFwd_b_node (L R : BinTree) :
    actFwd .b (.node L R) = .node (R.actFwd .b) (L.actFwd .c) := rfl
@[simp] theorem actFwd_c_node (L R : BinTree) :
    actFwd .c (.node L R) = .node (L.actFwd .a) (R.actFwd .a) := rfl

@[simp] theorem actInv_leaf (s : AutomatonState) (x : Int) : actInv s (.leaf x) = .leaf x := rfl
@[simp] theorem actInv_a_node (L R : BinTree) :
    actInv .a (.node L R) = .node (R.actInv .b) (L.actInv .c) := rfl
@[simp] theorem actInv_b_node (L R : BinTree) :
    actInv .b (.node L R) = .node (R.actInv .c) (L.actInv .b) := rfl
@[simp] theorem actInv_c_node (L R : BinTree) :
    actInv .c (.node L R) = .node (L.actInv .a) (R.actInv .a) := rfl

theorem applyK_def (t : BinTree) :
    t.applyK =
      BinTree.add (BinTree.add (BinTree.add (t.actInv .a) (t.actInv .b)) (t.actInv .c))
        (BinTree.add (BinTree.add (t.actFwd .a) (t.actFwd .b)) (t.actFwd .c)) := rfl

end BinTree

/-- Level-10 parity vector $\chi$ represented as a non-indexed `BinTree`. -/
def binLevelTenParity : BinTree :=
  Nat.rec (.leaf 1) (fun _ acc ↦ .node acc (acc.smul (-1))) 10

/-- Single strict recursion step on `BinTree` state pairs. -/
def binStepPair (p : BinTree × BinTree) : BinTree × BinTree :=
  ((BinTree.sub (BinTree.applyK p.1) (BinTree.smul 5 p.2)).force, p.1)

@[simp] theorem binStepPair_apply (p : BinTree × BinTree) :
    binStepPair p = ((BinTree.sub (BinTree.applyK p.1) (BinTree.smul 5 p.2)).force, p.1) := rfl

/-- $k$-step iteration of `binStepPair`. -/
def binIter : ℕ → BinTree × BinTree → BinTree × BinTree
  | 0, p => p
  | k + 1, p => binIter k (binStepPair p)

@[simp] theorem binIter_zero (p : BinTree × BinTree) : binIter 0 p = p := rfl
@[simp] theorem binIter_succ (k : ℕ) (p : BinTree × BinTree) :
    binIter (k + 1) p = binIter k (binStepPair p) := rfl

theorem binIter_add (a b : ℕ) (p : BinTree × BinTree) :
    binIter (a + b) p = binIter a (binIter b p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [binIter_succ, ih]

/-- Initial state pair $(u_1, u_0)$ as `BinTree`s. -/
def binPair0 : BinTree × BinTree :=
  (binLevelTenParity.applyK.force, binLevelTenParity.force)

theorem binPair0_def :
    binPair0 = (binLevelTenParity.applyK.force, binLevelTenParity.force) := rfl

/-- Shorthand constructor for `BinTree.node`. -/
abbrev nd := BinTree.node
/-- Shorthand constructor for `BinTree.leaf`. -/
abbrev lf := BinTree.leaf

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_0_q0 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-230)) (lf 230)) (nd (lf (-46)) (lf 46)))
              (nd (nd (lf 114) (lf (-114))) (nd (lf 22) (lf (-22)))))
            (nd
              (nd (nd (lf 26) (lf (-26))) (nd (lf 34) (lf (-34))))
              (nd (nd (lf 66) (lf (-66))) (nd (lf (-6)) (lf 6)))))
          (nd
            (nd
              (nd (nd (lf (-94)) (lf 94)) (nd (lf 62) (lf (-62))))
              (nd (nd (lf 14) (lf (-14))) (nd (lf (-74)) (lf 74))))
            (nd
              (nd (nd (lf 98) (lf (-98))) (nd (lf (-118)) (lf 118)))
              (nd (nd (lf (-34)) (lf 34)) (nd (lf 90) (lf (-90)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-94)) (lf 94)) (nd (lf 102) (lf (-102))))
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-58)) (lf 58))))
            (nd
              (nd (nd (lf 58) (lf (-58))) (nd (lf (-54)) (lf 54)))
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-206)) (lf 206)))))
          (nd
            (nd
              (nd (nd (lf 262) (lf (-262))) (nd (lf (-134)) (lf 134)))
              (nd (nd (lf (-34)) (lf 34)) (nd (lf (-6)) (lf 6))))
            (nd
              (nd (nd (lf 2) (lf (-2))) (nd (lf 86) (lf (-86))))
              (nd (nd (lf (-98)) (lf 98)) (nd (lf (-6)) (lf 6)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 26) (lf (-26))) (nd (lf 90) (lf (-90))))
              (nd (nd (lf 2) (lf (-2))) (nd (lf 46) (lf (-46)))))
            (nd
              (nd (nd (lf (-298)) (lf 298)) (nd (lf 118) (lf (-118))))
              (nd (nd (lf (-46)) (lf 46)) (nd (lf (-6)) (lf 6)))))
          (nd
            (nd
              (nd (nd (lf 58) (lf (-58))) (nd (lf (-122)) (lf 122)))
              (nd (nd (lf 10) (lf (-10))) (nd (lf 50) (lf (-50)))))
            (nd
              (nd (nd (lf 162) (lf (-162))) (nd (lf (-2)) (lf 2)))
              (nd (nd (lf 14) (lf (-14))) (nd (lf (-74)) (lf 74))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 98) (lf (-98))) (nd (lf (-118)) (lf 118)))
              (nd (nd (lf (-10)) (lf 10)) (nd (lf (-142)) (lf 142))))
            (nd
              (nd (nd (lf 162) (lf (-162))) (nd (lf (-134)) (lf 134)))
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-58)) (lf 58)))))
          (nd
            (nd
              (nd (nd (lf 2) (lf (-2))) (nd (lf 62) (lf (-62))))
              (nd (nd (lf 90) (lf (-90))) (nd (lf 46) (lf (-46)))))
            (nd
              (nd (nd (lf 62) (lf (-62))) (nd (lf (-234)) (lf 234)))
              (nd (nd (lf (-42)) (lf 42)) (nd (lf 22) (lf (-22)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 114) (lf (-114))) (nd (lf 10) (lf (-10))))
              (nd (nd (lf 102) (lf (-102))) (nd (lf (-234)) (lf 234))))
            (nd
              (nd (nd (lf 2) (lf (-2))) (nd (lf (-66)) (lf 66)))
              (nd (nd (lf 22) (lf (-22))) (nd (lf 86) (lf (-86))))))
          (nd
            (nd
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-90)) (lf 90)))
              (nd (nd (lf (-186)) (lf 186)) (nd (lf (-2)) (lf 2))))
            (nd
              (nd (nd (lf (-10)) (lf 10)) (nd (lf (-62)) (lf 62)))
              (nd (nd (lf (-198)) (lf 198)) (nd (lf (-118)) (lf 118))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 14) (lf (-14))) (nd (lf (-46)) (lf 46)))
              (nd (nd (lf (-186)) (lf 186)) (nd (lf (-134)) (lf 134))))
            (nd
              (nd (nd (lf 10) (lf (-10))) (nd (lf 114) (lf (-114))))
              (nd (nd (lf (-134)) (lf 134)) (nd (lf (-54)) (lf 54)))))
          (nd
            (nd
              (nd (nd (lf (-34)) (lf 34)) (nd (lf 58) (lf (-58))))
              (nd (nd (lf 166) (lf (-166))) (nd (lf 118) (lf (-118)))))
            (nd
              (nd (nd (lf 90) (lf (-90))) (nd (lf (-66)) (lf 66)))
              (nd (nd (lf 118) (lf (-118))) (nd (lf 34) (lf (-34))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 66) (lf (-66))) (nd (lf (-6)) (lf 6)))
              (nd (nd (lf 22) (lf (-22))) (nd (lf 62) (lf (-62)))))
            (nd
              (nd (nd (lf (-46)) (lf 46)) (nd (lf 58) (lf (-58))))
              (nd (nd (lf (-150)) (lf 150)) (nd (lf (-134)) (lf 134)))))
          (nd
            (nd
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-310)) (lf 310)))
              (nd (nd (lf (-134)) (lf 134)) (nd (lf (-122)) (lf 122))))
            (nd
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-90)) (lf 90)))
              (nd (nd (lf 146) (lf (-146))) (nd (lf 62) (lf (-62)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-34)) (lf 34)) (nd (lf 170) (lf (-170))))
              (nd (nd (lf (-198)) (lf 198)) (nd (lf (-118)) (lf 118))))
            (nd
              (nd (nd (lf 14) (lf (-14))) (nd (lf (-46)) (lf 46)))
              (nd (nd (lf 146) (lf (-146))) (nd (lf 102) (lf (-102))))))
          (nd
            (nd
              (nd (nd (lf (-98)) (lf 98)) (nd (lf (-6)) (lf 6)))
              (nd (nd (lf 118) (lf (-118))) (nd (lf 90) (lf (-90)))))
            (nd
              (nd (nd (lf (-42)) (lf 42)) (nd (lf 10) (lf (-10))))
              (nd (nd (lf 154) (lf (-154))) (nd (lf (-46)) (lf 46)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_0_q1 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-46)) (lf 46)) (nd (lf 154) (lf (-154))))
              (nd (nd (lf 10) (lf (-10))) (nd (lf (-42)) (lf 42))))
            (nd
              (nd (nd (lf 90) (lf (-90))) (nd (lf 118) (lf (-118))))
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-98)) (lf 98)))))
          (nd
            (nd
              (nd (nd (lf 102) (lf (-102))) (nd (lf 146) (lf (-146))))
              (nd (nd (lf (-46)) (lf 46)) (nd (lf 14) (lf (-14)))))
            (nd
              (nd (nd (lf (-118)) (lf 118)) (nd (lf (-198)) (lf 198)))
              (nd (nd (lf 170) (lf (-170))) (nd (lf (-34)) (lf 34))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 62) (lf (-62))) (nd (lf 146) (lf (-146))))
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-6)) (lf 6))))
            (nd
              (nd (nd (lf (-122)) (lf 122)) (nd (lf (-134)) (lf 134)))
              (nd (nd (lf (-310)) (lf 310)) (nd (lf (-90)) (lf 90)))))
          (nd
            (nd
              (nd (nd (lf (-134)) (lf 134)) (nd (lf (-150)) (lf 150)))
              (nd (nd (lf 58) (lf (-58))) (nd (lf (-46)) (lf 46))))
            (nd
              (nd (nd (lf 62) (lf (-62))) (nd (lf 22) (lf (-22))))
              (nd (nd (lf (-6)) (lf 6)) (nd (lf 66) (lf (-66))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 34) (lf (-34))) (nd (lf 118) (lf (-118))))
              (nd (nd (lf (-66)) (lf 66)) (nd (lf 90) (lf (-90)))))
            (nd
              (nd (nd (lf 118) (lf (-118))) (nd (lf 166) (lf (-166))))
              (nd (nd (lf 58) (lf (-58))) (nd (lf (-34)) (lf 34)))))
          (nd
            (nd
              (nd (nd (lf (-54)) (lf 54)) (nd (lf (-134)) (lf 134)))
              (nd (nd (lf 114) (lf (-114))) (nd (lf 10) (lf (-10)))))
            (nd
              (nd (nd (lf (-134)) (lf 134)) (nd (lf (-186)) (lf 186)))
              (nd (nd (lf (-46)) (lf 46)) (nd (lf 14) (lf (-14)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-118)) (lf 118)) (nd (lf (-198)) (lf 198)))
              (nd (nd (lf (-62)) (lf 62)) (nd (lf (-10)) (lf 10))))
            (nd
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-186)) (lf 186)))
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-2)) (lf 2)))))
          (nd
            (nd
              (nd (nd (lf 86) (lf (-86))) (nd (lf 22) (lf (-22))))
              (nd (nd (lf (-66)) (lf 66)) (nd (lf 2) (lf (-2)))))
            (nd
              (nd (nd (lf (-234)) (lf 234)) (nd (lf 102) (lf (-102))))
              (nd (nd (lf 10) (lf (-10))) (nd (lf 114) (lf (-114)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 22) (lf (-22))) (nd (lf (-42)) (lf 42)))
              (nd (nd (lf (-234)) (lf 234)) (nd (lf 62) (lf (-62)))))
            (nd
              (nd (nd (lf 46) (lf (-46))) (nd (lf 90) (lf (-90))))
              (nd (nd (lf 62) (lf (-62))) (nd (lf 2) (lf (-2))))))
          (nd
            (nd
              (nd (nd (lf (-58)) (lf 58)) (nd (lf (-6)) (lf 6)))
              (nd (nd (lf (-134)) (lf 134)) (nd (lf 162) (lf (-162)))))
            (nd
              (nd (nd (lf (-142)) (lf 142)) (nd (lf (-10)) (lf 10)))
              (nd (nd (lf (-118)) (lf 118)) (nd (lf 98) (lf (-98)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-74)) (lf 74)) (nd (lf 14) (lf (-14))))
              (nd (nd (lf (-2)) (lf 2)) (nd (lf 162) (lf (-162)))))
            (nd
              (nd (nd (lf 50) (lf (-50))) (nd (lf 10) (lf (-10))))
              (nd (nd (lf (-122)) (lf 122)) (nd (lf 58) (lf (-58))))))
          (nd
            (nd
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-46)) (lf 46)))
              (nd (nd (lf 118) (lf (-118))) (nd (lf (-298)) (lf 298))))
            (nd
              (nd (nd (lf 46) (lf (-46))) (nd (lf 2) (lf (-2))))
              (nd (nd (lf 90) (lf (-90))) (nd (lf 26) (lf (-26))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-98)) (lf 98)))
              (nd (nd (lf 86) (lf (-86))) (nd (lf 2) (lf (-2)))))
            (nd
              (nd (nd (lf (-6)) (lf 6)) (nd (lf (-34)) (lf 34)))
              (nd (nd (lf (-134)) (lf 134)) (nd (lf 262) (lf (-262))))))
          (nd
            (nd
              (nd (nd (lf (-206)) (lf 206)) (nd (lf (-90)) (lf 90)))
              (nd (nd (lf (-54)) (lf 54)) (nd (lf 58) (lf (-58)))))
            (nd
              (nd (nd (lf (-58)) (lf 58)) (nd (lf (-2)) (lf 2)))
              (nd (nd (lf 102) (lf (-102))) (nd (lf (-94)) (lf 94))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 90) (lf (-90))) (nd (lf (-34)) (lf 34)))
              (nd (nd (lf (-118)) (lf 118)) (nd (lf 98) (lf (-98)))))
            (nd
              (nd (nd (lf (-74)) (lf 74)) (nd (lf 14) (lf (-14))))
              (nd (nd (lf 62) (lf (-62))) (nd (lf (-94)) (lf 94)))))
          (nd
            (nd
              (nd (nd (lf (-6)) (lf 6)) (nd (lf 66) (lf (-66))))
              (nd (nd (lf 34) (lf (-34))) (nd (lf 26) (lf (-26)))))
            (nd
              (nd (nd (lf 22) (lf (-22))) (nd (lf 114) (lf (-114))))
              (nd (nd (lf (-46)) (lf 46)) (nd (lf (-230)) (lf 230)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_0_q2 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 230) (lf (-230))) (nd (lf 46) (lf (-46))))
              (nd (nd (lf (-114)) (lf 114)) (nd (lf (-22)) (lf 22))))
            (nd
              (nd (nd (lf (-26)) (lf 26)) (nd (lf (-34)) (lf 34)))
              (nd (nd (lf (-66)) (lf 66)) (nd (lf 6) (lf (-6))))))
          (nd
            (nd
              (nd (nd (lf 94) (lf (-94))) (nd (lf (-62)) (lf 62)))
              (nd (nd (lf (-14)) (lf 14)) (nd (lf 74) (lf (-74)))))
            (nd
              (nd (nd (lf (-98)) (lf 98)) (nd (lf 118) (lf (-118))))
              (nd (nd (lf 34) (lf (-34))) (nd (lf (-90)) (lf 90))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 94) (lf (-94))) (nd (lf (-102)) (lf 102)))
              (nd (nd (lf 2) (lf (-2))) (nd (lf 58) (lf (-58)))))
            (nd
              (nd (nd (lf (-58)) (lf 58)) (nd (lf 54) (lf (-54))))
              (nd (nd (lf 90) (lf (-90))) (nd (lf 206) (lf (-206))))))
          (nd
            (nd
              (nd (nd (lf (-262)) (lf 262)) (nd (lf 134) (lf (-134))))
              (nd (nd (lf 34) (lf (-34))) (nd (lf 6) (lf (-6)))))
            (nd
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-86)) (lf 86)))
              (nd (nd (lf 98) (lf (-98))) (nd (lf 6) (lf (-6))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-26)) (lf 26)) (nd (lf (-90)) (lf 90)))
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-46)) (lf 46))))
            (nd
              (nd (nd (lf 298) (lf (-298))) (nd (lf (-118)) (lf 118)))
              (nd (nd (lf 46) (lf (-46))) (nd (lf 6) (lf (-6))))))
          (nd
            (nd
              (nd (nd (lf (-58)) (lf 58)) (nd (lf 122) (lf (-122))))
              (nd (nd (lf (-10)) (lf 10)) (nd (lf (-50)) (lf 50))))
            (nd
              (nd (nd (lf (-162)) (lf 162)) (nd (lf 2) (lf (-2))))
              (nd (nd (lf (-14)) (lf 14)) (nd (lf 74) (lf (-74)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-98)) (lf 98)) (nd (lf 118) (lf (-118))))
              (nd (nd (lf 10) (lf (-10))) (nd (lf 142) (lf (-142)))))
            (nd
              (nd (nd (lf (-162)) (lf 162)) (nd (lf 134) (lf (-134))))
              (nd (nd (lf 6) (lf (-6))) (nd (lf 58) (lf (-58))))))
          (nd
            (nd
              (nd (nd (lf (-2)) (lf 2)) (nd (lf (-62)) (lf 62)))
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-46)) (lf 46))))
            (nd
              (nd (nd (lf (-62)) (lf 62)) (nd (lf 234) (lf (-234))))
              (nd (nd (lf 42) (lf (-42))) (nd (lf (-22)) (lf 22))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-114)) (lf 114)) (nd (lf (-10)) (lf 10)))
              (nd (nd (lf (-102)) (lf 102)) (nd (lf 234) (lf (-234)))))
            (nd
              (nd (nd (lf (-2)) (lf 2)) (nd (lf 66) (lf (-66))))
              (nd (nd (lf (-22)) (lf 22)) (nd (lf (-86)) (lf 86)))))
          (nd
            (nd
              (nd (nd (lf 2) (lf (-2))) (nd (lf 90) (lf (-90))))
              (nd (nd (lf 186) (lf (-186))) (nd (lf 2) (lf (-2)))))
            (nd
              (nd (nd (lf 10) (lf (-10))) (nd (lf 62) (lf (-62))))
              (nd (nd (lf 198) (lf (-198))) (nd (lf 118) (lf (-118)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-14)) (lf 14)) (nd (lf 46) (lf (-46))))
              (nd (nd (lf 186) (lf (-186))) (nd (lf 134) (lf (-134)))))
            (nd
              (nd (nd (lf (-10)) (lf 10)) (nd (lf (-114)) (lf 114)))
              (nd (nd (lf 134) (lf (-134))) (nd (lf 54) (lf (-54))))))
          (nd
            (nd
              (nd (nd (lf 34) (lf (-34))) (nd (lf (-58)) (lf 58)))
              (nd (nd (lf (-166)) (lf 166)) (nd (lf (-118)) (lf 118))))
            (nd
              (nd (nd (lf (-90)) (lf 90)) (nd (lf 66) (lf (-66))))
              (nd (nd (lf (-118)) (lf 118)) (nd (lf (-34)) (lf 34)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-66)) (lf 66)) (nd (lf 6) (lf (-6))))
              (nd (nd (lf (-22)) (lf 22)) (nd (lf (-62)) (lf 62))))
            (nd
              (nd (nd (lf 46) (lf (-46))) (nd (lf (-58)) (lf 58)))
              (nd (nd (lf 150) (lf (-150))) (nd (lf 134) (lf (-134))))))
          (nd
            (nd
              (nd (nd (lf 90) (lf (-90))) (nd (lf 310) (lf (-310))))
              (nd (nd (lf 134) (lf (-134))) (nd (lf 122) (lf (-122)))))
            (nd
              (nd (nd (lf 6) (lf (-6))) (nd (lf 90) (lf (-90))))
              (nd (nd (lf (-146)) (lf 146)) (nd (lf (-62)) (lf 62))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 34) (lf (-34))) (nd (lf (-170)) (lf 170)))
              (nd (nd (lf 198) (lf (-198))) (nd (lf 118) (lf (-118)))))
            (nd
              (nd (nd (lf (-14)) (lf 14)) (nd (lf 46) (lf (-46))))
              (nd (nd (lf (-146)) (lf 146)) (nd (lf (-102)) (lf 102)))))
          (nd
            (nd
              (nd (nd (lf 98) (lf (-98))) (nd (lf 6) (lf (-6))))
              (nd (nd (lf (-118)) (lf 118)) (nd (lf (-90)) (lf 90))))
            (nd
              (nd (nd (lf 42) (lf (-42))) (nd (lf (-10)) (lf 10)))
              (nd (nd (lf (-154)) (lf 154)) (nd (lf 46) (lf (-46))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_0_q3 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 46) (lf (-46))) (nd (lf (-154)) (lf 154)))
              (nd (nd (lf (-10)) (lf 10)) (nd (lf 42) (lf (-42)))))
            (nd
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-118)) (lf 118)))
              (nd (nd (lf 6) (lf (-6))) (nd (lf 98) (lf (-98))))))
          (nd
            (nd
              (nd (nd (lf (-102)) (lf 102)) (nd (lf (-146)) (lf 146)))
              (nd (nd (lf 46) (lf (-46))) (nd (lf (-14)) (lf 14))))
            (nd
              (nd (nd (lf 118) (lf (-118))) (nd (lf 198) (lf (-198))))
              (nd (nd (lf (-170)) (lf 170)) (nd (lf 34) (lf (-34)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-62)) (lf 62)) (nd (lf (-146)) (lf 146)))
              (nd (nd (lf 90) (lf (-90))) (nd (lf 6) (lf (-6)))))
            (nd
              (nd (nd (lf 122) (lf (-122))) (nd (lf 134) (lf (-134))))
              (nd (nd (lf 310) (lf (-310))) (nd (lf 90) (lf (-90))))))
          (nd
            (nd
              (nd (nd (lf 134) (lf (-134))) (nd (lf 150) (lf (-150))))
              (nd (nd (lf (-58)) (lf 58)) (nd (lf 46) (lf (-46)))))
            (nd
              (nd (nd (lf (-62)) (lf 62)) (nd (lf (-22)) (lf 22)))
              (nd (nd (lf 6) (lf (-6))) (nd (lf (-66)) (lf 66)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-34)) (lf 34)) (nd (lf (-118)) (lf 118)))
              (nd (nd (lf 66) (lf (-66))) (nd (lf (-90)) (lf 90))))
            (nd
              (nd (nd (lf (-118)) (lf 118)) (nd (lf (-166)) (lf 166)))
              (nd (nd (lf (-58)) (lf 58)) (nd (lf 34) (lf (-34))))))
          (nd
            (nd
              (nd (nd (lf 54) (lf (-54))) (nd (lf 134) (lf (-134))))
              (nd (nd (lf (-114)) (lf 114)) (nd (lf (-10)) (lf 10))))
            (nd
              (nd (nd (lf 134) (lf (-134))) (nd (lf 186) (lf (-186))))
              (nd (nd (lf 46) (lf (-46))) (nd (lf (-14)) (lf 14))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 118) (lf (-118))) (nd (lf 198) (lf (-198))))
              (nd (nd (lf 62) (lf (-62))) (nd (lf 10) (lf (-10)))))
            (nd
              (nd (nd (lf 2) (lf (-2))) (nd (lf 186) (lf (-186))))
              (nd (nd (lf 90) (lf (-90))) (nd (lf 2) (lf (-2))))))
          (nd
            (nd
              (nd (nd (lf (-86)) (lf 86)) (nd (lf (-22)) (lf 22)))
              (nd (nd (lf 66) (lf (-66))) (nd (lf (-2)) (lf 2))))
            (nd
              (nd (nd (lf 234) (lf (-234))) (nd (lf (-102)) (lf 102)))
              (nd (nd (lf (-10)) (lf 10)) (nd (lf (-114)) (lf 114))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-22)) (lf 22)) (nd (lf 42) (lf (-42))))
              (nd (nd (lf 234) (lf (-234))) (nd (lf (-62)) (lf 62))))
            (nd
              (nd (nd (lf (-46)) (lf 46)) (nd (lf (-90)) (lf 90)))
              (nd (nd (lf (-62)) (lf 62)) (nd (lf (-2)) (lf 2)))))
          (nd
            (nd
              (nd (nd (lf 58) (lf (-58))) (nd (lf 6) (lf (-6))))
              (nd (nd (lf 134) (lf (-134))) (nd (lf (-162)) (lf 162))))
            (nd
              (nd (nd (lf 142) (lf (-142))) (nd (lf 10) (lf (-10))))
              (nd (nd (lf 118) (lf (-118))) (nd (lf (-98)) (lf 98))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 74) (lf (-74))) (nd (lf (-14)) (lf 14)))
              (nd (nd (lf 2) (lf (-2))) (nd (lf (-162)) (lf 162))))
            (nd
              (nd (nd (lf (-50)) (lf 50)) (nd (lf (-10)) (lf 10)))
              (nd (nd (lf 122) (lf (-122))) (nd (lf (-58)) (lf 58)))))
          (nd
            (nd
              (nd (nd (lf 6) (lf (-6))) (nd (lf 46) (lf (-46))))
              (nd (nd (lf (-118)) (lf 118)) (nd (lf 298) (lf (-298)))))
            (nd
              (nd (nd (lf (-46)) (lf 46)) (nd (lf (-2)) (lf 2)))
              (nd (nd (lf (-90)) (lf 90)) (nd (lf (-26)) (lf 26)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 6) (lf (-6))) (nd (lf 98) (lf (-98))))
              (nd (nd (lf (-86)) (lf 86)) (nd (lf (-2)) (lf 2))))
            (nd
              (nd (nd (lf 6) (lf (-6))) (nd (lf 34) (lf (-34))))
              (nd (nd (lf 134) (lf (-134))) (nd (lf (-262)) (lf 262)))))
          (nd
            (nd
              (nd (nd (lf 206) (lf (-206))) (nd (lf 90) (lf (-90))))
              (nd (nd (lf 54) (lf (-54))) (nd (lf (-58)) (lf 58))))
            (nd
              (nd (nd (lf 58) (lf (-58))) (nd (lf 2) (lf (-2))))
              (nd (nd (lf (-102)) (lf 102)) (nd (lf 94) (lf (-94)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-90)) (lf 90)) (nd (lf 34) (lf (-34))))
              (nd (nd (lf 118) (lf (-118))) (nd (lf (-98)) (lf 98))))
            (nd
              (nd (nd (lf 74) (lf (-74))) (nd (lf (-14)) (lf 14)))
              (nd (nd (lf (-62)) (lf 62)) (nd (lf 94) (lf (-94))))))
          (nd
            (nd
              (nd (nd (lf 6) (lf (-6))) (nd (lf (-66)) (lf 66)))
              (nd (nd (lf (-34)) (lf 34)) (nd (lf (-26)) (lf 26))))
            (nd
              (nd (nd (lf (-22)) (lf 22)) (nd (lf (-114)) (lf 114)))
              (nd (nd (lf 46) (lf (-46))) (nd (lf 230) (lf (-230))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_0 : BinTree :=
  nd (nd binVec4_0_q0 binVec4_0_q1) (nd binVec4_0_q2 binVec4_0_q3)

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_1_q0 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-79)) (lf 79)) (nd (lf 7) (lf (-7))))
              (nd (nd (lf 23) (lf (-23))) (nd (lf (-11)) (lf 11))))
            (nd
              (nd (nd (lf (-29)) (lf 29)) (nd (lf 1) (lf (-1))))
              (nd (nd (lf 45) (lf (-45))) (nd (lf (-53)) (lf 53)))))
          (nd
            (nd
              (nd (nd (lf (-29)) (lf 29)) (nd (lf 9) (lf (-9))))
              (nd (nd (lf (-11)) (lf 11)) (nd (lf (-37)) (lf 37))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-61)) (lf 61)))
              (nd (nd (lf 23) (lf (-23))) (nd (lf 61) (lf (-61)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-29)) (lf 29)) (nd (lf 25) (lf (-25))))
              (nd (nd (lf (-63)) (lf 63)) (nd (lf (-41)) (lf 41))))
            (nd
              (nd (nd (lf 1) (lf (-1))) (nd (lf 11) (lf (-11))))
              (nd (nd (lf (-45)) (lf 45)) (nd (lf (-99)) (lf 99)))))
          (nd
            (nd
              (nd (nd (lf 53) (lf (-53))) (nd (lf (-73)) (lf 73)))
              (nd (nd (lf (-33)) (lf 33)) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf (-49)) (lf 49)) (nd (lf 57) (lf (-57))))
              (nd (nd (lf (-23)) (lf 23)) (nd (lf (-53)) (lf 53)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-29)) (lf 29)) (nd (lf 21) (lf (-21))))
              (nd (nd (lf (-3)) (lf 3)) (nd (lf (-13)) (lf 13))))
            (nd
              (nd (nd (lf (-63)) (lf 63)) (nd (lf 15) (lf (-15))))
              (nd (nd (lf (-37)) (lf 37)) (nd (lf 21) (lf (-21))))))
          (nd
            (nd
              (nd (nd (lf 1) (lf (-1))) (nd (lf 3) (lf (-3))))
              (nd (nd (lf 43) (lf (-43))) (nd (lf 85) (lf (-85)))))
            (nd
              (nd (nd (lf 63) (lf (-63))) (nd (lf 17) (lf (-17))))
              (nd (nd (lf 1) (lf (-1))) (nd (lf (-37)) (lf 37))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-77)) (lf 77)))
              (nd (nd (lf (-5)) (lf 5)) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf 63) (lf (-63))) (nd (lf (-27)) (lf 27)))
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-41)) (lf 41)))))
          (nd
            (nd
              (nd (nd (lf (-49)) (lf 49)) (nd (lf 57) (lf (-57))))
              (nd (nd (lf 29) (lf (-29))) (nd (lf (-13)) (lf 13))))
            (nd
              (nd (nd (lf 37) (lf (-37))) (nd (lf (-97)) (lf 97)))
              (nd (nd (lf (-37)) (lf 37)) (nd (lf (-11)) (lf 11))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 23) (lf (-23))) (nd (lf (-11)) (lf 11)))
              (nd (nd (lf 37) (lf (-37))) (nd (lf (-97)) (lf 97))))
            (nd
              (nd (nd (lf (-3)) (lf 3)) (nd (lf 15) (lf (-15))))
              (nd (nd (lf (-9)) (lf 9)) (nd (lf 57) (lf (-57))))))
          (nd
            (nd
              (nd (nd (lf (-63)) (lf 63)) (nd (lf (-41)) (lf 41)))
              (nd (nd (lf (-53)) (lf 53)) (nd (lf 17) (lf (-17)))))
            (nd
              (nd (nd (lf (-5)) (lf 5)) (nd (lf (-3)) (lf 3)))
              (nd (nd (lf (-19)) (lf 19)) (nd (lf (-61)) (lf 61))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-11)) (lf 11)) (nd (lf (-61)) (lf 61)))
              (nd (nd (lf (-53)) (lf 53)) (nd (lf (-27)) (lf 27))))
            (nd
              (nd (nd (lf 43) (lf (-43))) (nd (lf 53) (lf (-53))))
              (nd (nd (lf (-35)) (lf 35)) (nd (lf 11) (lf (-11))))))
          (nd
            (nd
              (nd (nd (lf (-33)) (lf 33)) (nd (lf 53) (lf (-53))))
              (nd (nd (lf 65) (lf (-65))) (nd (lf 15) (lf (-15)))))
            (nd
              (nd (nd (lf 29) (lf (-29))) (nd (lf 15) (lf (-15))))
              (nd (nd (lf 27) (lf (-27))) (nd (lf 1) (lf (-1))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 45) (lf (-45))) (nd (lf 39) (lf (-39))))
              (nd (nd (lf (-9)) (lf 9)) (nd (lf 57) (lf (-57)))))
            (nd
              (nd (nd (lf (-37)) (lf 37)) (nd (lf 53) (lf (-53))))
              (nd (nd (lf (-63)) (lf 63)) (nd (lf (-73)) (lf 73)))))
          (nd
            (nd
              (nd (nd (lf (-45)) (lf 45)) (nd (lf (-67)) (lf 67)))
              (nd (nd (lf (-35)) (lf 35)) (nd (lf 3) (lf (-3)))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-41)) (lf 41)))
              (nd (nd (lf 31) (lf (-31))) (nd (lf 9) (lf (-9)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 23) (lf (-23))) (nd (lf 13) (lf (-13))))
              (nd (nd (lf (-19)) (lf 19)) (nd (lf (-77)) (lf 77))))
            (nd
              (nd (nd (lf 1) (lf (-1))) (nd (lf (-61)) (lf 61)))
              (nd (nd (lf 31) (lf (-31))) (nd (lf 25) (lf (-25))))))
          (nd
            (nd
              (nd (nd (lf (-23)) (lf 23)) (nd (lf 39) (lf (-39))))
              (nd (nd (lf 27) (lf (-27))) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf (-37)) (lf 37)) (nd (lf (-11)) (lf 11)))
              (nd (nd (lf 37) (lf (-37))) (nd (lf 7) (lf (-7))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_1_q1 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 7) (lf (-7))) (nd (lf 37) (lf (-37))))
              (nd (nd (lf (-11)) (lf 11)) (nd (lf (-37)) (lf 37))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf 27) (lf (-27))))
              (nd (nd (lf 39) (lf (-39))) (nd (lf (-23)) (lf 23)))))
          (nd
            (nd
              (nd (nd (lf 25) (lf (-25))) (nd (lf 31) (lf (-31))))
              (nd (nd (lf (-61)) (lf 61)) (nd (lf 1) (lf (-1)))))
            (nd
              (nd (nd (lf (-77)) (lf 77)) (nd (lf (-19)) (lf 19)))
              (nd (nd (lf 13) (lf (-13))) (nd (lf 23) (lf (-23)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 9) (lf (-9))) (nd (lf 31) (lf (-31))))
              (nd (nd (lf (-41)) (lf 41)) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf 3) (lf (-3))) (nd (lf (-35)) (lf 35)))
              (nd (nd (lf (-67)) (lf 67)) (nd (lf (-45)) (lf 45)))))
          (nd
            (nd
              (nd (nd (lf (-73)) (lf 73)) (nd (lf (-63)) (lf 63)))
              (nd (nd (lf 53) (lf (-53))) (nd (lf (-37)) (lf 37))))
            (nd
              (nd (nd (lf 57) (lf (-57))) (nd (lf (-9)) (lf 9)))
              (nd (nd (lf 39) (lf (-39))) (nd (lf 45) (lf (-45))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 1) (lf (-1))) (nd (lf 27) (lf (-27))))
              (nd (nd (lf 15) (lf (-15))) (nd (lf 29) (lf (-29)))))
            (nd
              (nd (nd (lf 15) (lf (-15))) (nd (lf 65) (lf (-65))))
              (nd (nd (lf 53) (lf (-53))) (nd (lf (-33)) (lf 33)))))
          (nd
            (nd
              (nd (nd (lf 11) (lf (-11))) (nd (lf (-35)) (lf 35)))
              (nd (nd (lf 53) (lf (-53))) (nd (lf 43) (lf (-43)))))
            (nd
              (nd (nd (lf (-27)) (lf 27)) (nd (lf (-53)) (lf 53)))
              (nd (nd (lf (-61)) (lf 61)) (nd (lf (-11)) (lf 11))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-61)) (lf 61)) (nd (lf (-19)) (lf 19)))
              (nd (nd (lf (-3)) (lf 3)) (nd (lf (-5)) (lf 5))))
            (nd
              (nd (nd (lf 17) (lf (-17))) (nd (lf (-53)) (lf 53)))
              (nd (nd (lf (-41)) (lf 41)) (nd (lf (-63)) (lf 63)))))
          (nd
            (nd
              (nd (nd (lf 57) (lf (-57))) (nd (lf (-9)) (lf 9)))
              (nd (nd (lf 15) (lf (-15))) (nd (lf (-3)) (lf 3))))
            (nd
              (nd (nd (lf (-97)) (lf 97)) (nd (lf 37) (lf (-37))))
              (nd (nd (lf (-11)) (lf 11)) (nd (lf 23) (lf (-23)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-11)) (lf 11)) (nd (lf (-37)) (lf 37)))
              (nd (nd (lf (-97)) (lf 97)) (nd (lf 37) (lf (-37)))))
            (nd
              (nd (nd (lf (-13)) (lf 13)) (nd (lf 29) (lf (-29))))
              (nd (nd (lf 57) (lf (-57))) (nd (lf (-49)) (lf 49)))))
          (nd
            (nd
              (nd (nd (lf (-41)) (lf 41)) (nd (lf 21) (lf (-21))))
              (nd (nd (lf (-27)) (lf 27)) (nd (lf 63) (lf (-63)))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-5)) (lf 5)))
              (nd (nd (lf (-77)) (lf 77)) (nd (lf 21) (lf (-21)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-37)) (lf 37)) (nd (lf 1) (lf (-1))))
              (nd (nd (lf 17) (lf (-17))) (nd (lf 63) (lf (-63)))))
            (nd
              (nd (nd (lf 85) (lf (-85))) (nd (lf 43) (lf (-43))))
              (nd (nd (lf 3) (lf (-3))) (nd (lf 1) (lf (-1))))))
          (nd
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-37)) (lf 37)))
              (nd (nd (lf 15) (lf (-15))) (nd (lf (-63)) (lf 63))))
            (nd
              (nd (nd (lf (-13)) (lf 13)) (nd (lf (-3)) (lf 3)))
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-29)) (lf 29)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-53)) (lf 53)) (nd (lf (-23)) (lf 23)))
              (nd (nd (lf 57) (lf (-57))) (nd (lf (-49)) (lf 49))))
            (nd
              (nd (nd (lf 21) (lf (-21))) (nd (lf (-33)) (lf 33)))
              (nd (nd (lf (-73)) (lf 73)) (nd (lf 53) (lf (-53))))))
          (nd
            (nd
              (nd (nd (lf (-99)) (lf 99)) (nd (lf (-45)) (lf 45)))
              (nd (nd (lf 11) (lf (-11))) (nd (lf 1) (lf (-1)))))
            (nd
              (nd (nd (lf (-41)) (lf 41)) (nd (lf (-63)) (lf 63)))
              (nd (nd (lf 25) (lf (-25))) (nd (lf (-29)) (lf 29))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 61) (lf (-61))) (nd (lf 23) (lf (-23))))
              (nd (nd (lf (-61)) (lf 61)) (nd (lf 21) (lf (-21)))))
            (nd
              (nd (nd (lf (-37)) (lf 37)) (nd (lf (-11)) (lf 11)))
              (nd (nd (lf 9) (lf (-9))) (nd (lf (-29)) (lf 29)))))
          (nd
            (nd
              (nd (nd (lf (-53)) (lf 53)) (nd (lf 45) (lf (-45))))
              (nd (nd (lf 1) (lf (-1))) (nd (lf (-29)) (lf 29))))
            (nd
              (nd (nd (lf (-11)) (lf 11)) (nd (lf 23) (lf (-23))))
              (nd (nd (lf 7) (lf (-7))) (nd (lf (-79)) (lf 79)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_1_q2 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 79) (lf (-79))) (nd (lf (-7)) (lf 7)))
              (nd (nd (lf (-23)) (lf 23)) (nd (lf 11) (lf (-11)))))
            (nd
              (nd (nd (lf 29) (lf (-29))) (nd (lf (-1)) (lf 1)))
              (nd (nd (lf (-45)) (lf 45)) (nd (lf 53) (lf (-53))))))
          (nd
            (nd
              (nd (nd (lf 29) (lf (-29))) (nd (lf (-9)) (lf 9)))
              (nd (nd (lf 11) (lf (-11))) (nd (lf 37) (lf (-37)))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 61) (lf (-61))))
              (nd (nd (lf (-23)) (lf 23)) (nd (lf (-61)) (lf 61))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 29) (lf (-29))) (nd (lf (-25)) (lf 25)))
              (nd (nd (lf 63) (lf (-63))) (nd (lf 41) (lf (-41)))))
            (nd
              (nd (nd (lf (-1)) (lf 1)) (nd (lf (-11)) (lf 11)))
              (nd (nd (lf 45) (lf (-45))) (nd (lf 99) (lf (-99))))))
          (nd
            (nd
              (nd (nd (lf (-53)) (lf 53)) (nd (lf 73) (lf (-73))))
              (nd (nd (lf 33) (lf (-33))) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf 49) (lf (-49))) (nd (lf (-57)) (lf 57)))
              (nd (nd (lf 23) (lf (-23))) (nd (lf 53) (lf (-53))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 29) (lf (-29))) (nd (lf (-21)) (lf 21)))
              (nd (nd (lf 3) (lf (-3))) (nd (lf 13) (lf (-13)))))
            (nd
              (nd (nd (lf 63) (lf (-63))) (nd (lf (-15)) (lf 15)))
              (nd (nd (lf 37) (lf (-37))) (nd (lf (-21)) (lf 21)))))
          (nd
            (nd
              (nd (nd (lf (-1)) (lf 1)) (nd (lf (-3)) (lf 3)))
              (nd (nd (lf (-43)) (lf 43)) (nd (lf (-85)) (lf 85))))
            (nd
              (nd (nd (lf (-63)) (lf 63)) (nd (lf (-17)) (lf 17)))
              (nd (nd (lf (-1)) (lf 1)) (nd (lf 37) (lf (-37)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 77) (lf (-77))))
              (nd (nd (lf 5) (lf (-5))) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf (-63)) (lf 63)) (nd (lf 27) (lf (-27))))
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 41) (lf (-41))))))
          (nd
            (nd
              (nd (nd (lf 49) (lf (-49))) (nd (lf (-57)) (lf 57)))
              (nd (nd (lf (-29)) (lf 29)) (nd (lf 13) (lf (-13)))))
            (nd
              (nd (nd (lf (-37)) (lf 37)) (nd (lf 97) (lf (-97))))
              (nd (nd (lf 37) (lf (-37))) (nd (lf 11) (lf (-11)))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-23)) (lf 23)) (nd (lf 11) (lf (-11))))
              (nd (nd (lf (-37)) (lf 37)) (nd (lf 97) (lf (-97)))))
            (nd
              (nd (nd (lf 3) (lf (-3))) (nd (lf (-15)) (lf 15)))
              (nd (nd (lf 9) (lf (-9))) (nd (lf (-57)) (lf 57)))))
          (nd
            (nd
              (nd (nd (lf 63) (lf (-63))) (nd (lf 41) (lf (-41))))
              (nd (nd (lf 53) (lf (-53))) (nd (lf (-17)) (lf 17))))
            (nd
              (nd (nd (lf 5) (lf (-5))) (nd (lf 3) (lf (-3))))
              (nd (nd (lf 19) (lf (-19))) (nd (lf 61) (lf (-61)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 11) (lf (-11))) (nd (lf 61) (lf (-61))))
              (nd (nd (lf 53) (lf (-53))) (nd (lf 27) (lf (-27)))))
            (nd
              (nd (nd (lf (-43)) (lf 43)) (nd (lf (-53)) (lf 53)))
              (nd (nd (lf 35) (lf (-35))) (nd (lf (-11)) (lf 11)))))
          (nd
            (nd
              (nd (nd (lf 33) (lf (-33))) (nd (lf (-53)) (lf 53)))
              (nd (nd (lf (-65)) (lf 65)) (nd (lf (-15)) (lf 15))))
            (nd
              (nd (nd (lf (-29)) (lf 29)) (nd (lf (-15)) (lf 15)))
              (nd (nd (lf (-27)) (lf 27)) (nd (lf (-1)) (lf 1)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-45)) (lf 45)) (nd (lf (-39)) (lf 39)))
              (nd (nd (lf 9) (lf (-9))) (nd (lf (-57)) (lf 57))))
            (nd
              (nd (nd (lf 37) (lf (-37))) (nd (lf (-53)) (lf 53)))
              (nd (nd (lf 63) (lf (-63))) (nd (lf 73) (lf (-73))))))
          (nd
            (nd
              (nd (nd (lf 45) (lf (-45))) (nd (lf 67) (lf (-67))))
              (nd (nd (lf 35) (lf (-35))) (nd (lf (-3)) (lf 3))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 41) (lf (-41))))
              (nd (nd (lf (-31)) (lf 31)) (nd (lf (-9)) (lf 9))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-23)) (lf 23)) (nd (lf (-13)) (lf 13)))
              (nd (nd (lf 19) (lf (-19))) (nd (lf 77) (lf (-77)))))
            (nd
              (nd (nd (lf (-1)) (lf 1)) (nd (lf 61) (lf (-61))))
              (nd (nd (lf (-31)) (lf 31)) (nd (lf (-25)) (lf 25)))))
          (nd
            (nd
              (nd (nd (lf 23) (lf (-23))) (nd (lf (-39)) (lf 39)))
              (nd (nd (lf (-27)) (lf 27)) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf 37) (lf (-37))) (nd (lf 11) (lf (-11))))
              (nd (nd (lf (-37)) (lf 37)) (nd (lf (-7)) (lf 7)))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_1_q3 : BinTree :=
  (nd
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-7)) (lf 7)) (nd (lf (-37)) (lf 37)))
              (nd (nd (lf 11) (lf (-11))) (nd (lf 37) (lf (-37)))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf (-27)) (lf 27)))
              (nd (nd (lf (-39)) (lf 39)) (nd (lf 23) (lf (-23))))))
          (nd
            (nd
              (nd (nd (lf (-25)) (lf 25)) (nd (lf (-31)) (lf 31)))
              (nd (nd (lf 61) (lf (-61))) (nd (lf (-1)) (lf 1))))
            (nd
              (nd (nd (lf 77) (lf (-77))) (nd (lf 19) (lf (-19))))
              (nd (nd (lf (-13)) (lf 13)) (nd (lf (-23)) (lf 23))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-9)) (lf 9)) (nd (lf (-31)) (lf 31)))
              (nd (nd (lf 41) (lf (-41))) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf (-3)) (lf 3)) (nd (lf 35) (lf (-35))))
              (nd (nd (lf 67) (lf (-67))) (nd (lf 45) (lf (-45))))))
          (nd
            (nd
              (nd (nd (lf 73) (lf (-73))) (nd (lf 63) (lf (-63))))
              (nd (nd (lf (-53)) (lf 53)) (nd (lf 37) (lf (-37)))))
            (nd
              (nd (nd (lf (-57)) (lf 57)) (nd (lf 9) (lf (-9))))
              (nd (nd (lf (-39)) (lf 39)) (nd (lf (-45)) (lf 45)))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf (-1)) (lf 1)) (nd (lf (-27)) (lf 27)))
              (nd (nd (lf (-15)) (lf 15)) (nd (lf (-29)) (lf 29))))
            (nd
              (nd (nd (lf (-15)) (lf 15)) (nd (lf (-65)) (lf 65)))
              (nd (nd (lf (-53)) (lf 53)) (nd (lf 33) (lf (-33))))))
          (nd
            (nd
              (nd (nd (lf (-11)) (lf 11)) (nd (lf 35) (lf (-35))))
              (nd (nd (lf (-53)) (lf 53)) (nd (lf (-43)) (lf 43))))
            (nd
              (nd (nd (lf 27) (lf (-27))) (nd (lf 53) (lf (-53))))
              (nd (nd (lf 61) (lf (-61))) (nd (lf 11) (lf (-11)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 61) (lf (-61))) (nd (lf 19) (lf (-19))))
              (nd (nd (lf 3) (lf (-3))) (nd (lf 5) (lf (-5)))))
            (nd
              (nd (nd (lf (-17)) (lf 17)) (nd (lf 53) (lf (-53))))
              (nd (nd (lf 41) (lf (-41))) (nd (lf 63) (lf (-63))))))
          (nd
            (nd
              (nd (nd (lf (-57)) (lf 57)) (nd (lf 9) (lf (-9))))
              (nd (nd (lf (-15)) (lf 15)) (nd (lf 3) (lf (-3)))))
            (nd
              (nd (nd (lf 97) (lf (-97))) (nd (lf (-37)) (lf 37)))
              (nd (nd (lf 11) (lf (-11))) (nd (lf (-23)) (lf 23))))))))
    (nd
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 11) (lf (-11))) (nd (lf 37) (lf (-37))))
              (nd (nd (lf 97) (lf (-97))) (nd (lf (-37)) (lf 37))))
            (nd
              (nd (nd (lf 13) (lf (-13))) (nd (lf (-29)) (lf 29)))
              (nd (nd (lf (-57)) (lf 57)) (nd (lf 49) (lf (-49))))))
          (nd
            (nd
              (nd (nd (lf 41) (lf (-41))) (nd (lf (-21)) (lf 21)))
              (nd (nd (lf 27) (lf (-27))) (nd (lf (-63)) (lf 63))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 5) (lf (-5))))
              (nd (nd (lf 77) (lf (-77))) (nd (lf (-21)) (lf 21))))))
        (nd
          (nd
            (nd
              (nd (nd (lf 37) (lf (-37))) (nd (lf (-1)) (lf 1)))
              (nd (nd (lf (-17)) (lf 17)) (nd (lf (-63)) (lf 63))))
            (nd
              (nd (nd (lf (-85)) (lf 85)) (nd (lf (-43)) (lf 43)))
              (nd (nd (lf (-3)) (lf 3)) (nd (lf (-1)) (lf 1)))))
          (nd
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 37) (lf (-37))))
              (nd (nd (lf (-15)) (lf 15)) (nd (lf 63) (lf (-63)))))
            (nd
              (nd (nd (lf 13) (lf (-13))) (nd (lf 3) (lf (-3))))
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 29) (lf (-29))))))))
      (nd
        (nd
          (nd
            (nd
              (nd (nd (lf 53) (lf (-53))) (nd (lf 23) (lf (-23))))
              (nd (nd (lf (-57)) (lf 57)) (nd (lf 49) (lf (-49)))))
            (nd
              (nd (nd (lf (-21)) (lf 21)) (nd (lf 33) (lf (-33))))
              (nd (nd (lf 73) (lf (-73))) (nd (lf (-53)) (lf 53)))))
          (nd
            (nd
              (nd (nd (lf 99) (lf (-99))) (nd (lf 45) (lf (-45))))
              (nd (nd (lf (-11)) (lf 11)) (nd (lf (-1)) (lf 1))))
            (nd
              (nd (nd (lf 41) (lf (-41))) (nd (lf 63) (lf (-63))))
              (nd (nd (lf (-25)) (lf 25)) (nd (lf 29) (lf (-29)))))))
        (nd
          (nd
            (nd
              (nd (nd (lf (-61)) (lf 61)) (nd (lf (-23)) (lf 23)))
              (nd (nd (lf 61) (lf (-61))) (nd (lf (-21)) (lf 21))))
            (nd
              (nd (nd (lf 37) (lf (-37))) (nd (lf 11) (lf (-11))))
              (nd (nd (lf (-9)) (lf 9)) (nd (lf 29) (lf (-29))))))
          (nd
            (nd
              (nd (nd (lf 53) (lf (-53))) (nd (lf (-45)) (lf 45)))
              (nd (nd (lf (-1)) (lf 1)) (nd (lf 29) (lf (-29)))))
            (nd
              (nd (nd (lf 11) (lf (-11))) (nd (lf (-23)) (lf 23)))
              (nd (nd (lf (-7)) (lf 7)) (nd (lf 79) (lf (-79))))))))))

/-- Level-10 recursion checkpoint subtree. -/
def binVec4_1 : BinTree :=
  nd (nd binVec4_1_q0 binVec4_1_q1) (nd binVec4_1_q2 binVec4_1_q3)

/-- Step-4 checkpoint pair $(u_5, u_4)$ as `BinTree`s. -/
def binPair4 : BinTree × BinTree := (binVec4_0, binVec4_1)

theorem binStep_0_4 : binIter 4 binPair0 = binPair4 := rfl

end Papers.arxiv_2610_30662
