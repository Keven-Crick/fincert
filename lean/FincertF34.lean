/-!
# FincertF34: certified bridge for Erdős–Rogers f₃,₄ cases

Pure Lean 4 core (no imports, no Mathlib). Standard axioms only.
It contains the FincertDescent library (lean/FincertDescent.lean) verbatim, plus:
* `row0_exact`: in a canonical graph with `deg 0 = δ`, the neighbours of 0 are exactly `[n-δ, n)`.
  These are the unit clauses the CNF uses.
* `Spec n k G`: G is symmetric, irreflexive and K4-free on `[n]`, and every vertex set of size `≥ k+1`
  contains a triangle. Lemma `spec_relabel` shows Spec is invariant under transpositions.
* `cubeVal`/`cubeVal_lt`: cube identifiers are the MSB-first values of the declared split bits.
* `f34_bridge`: if every (δ, cube) case is refuted, no graph satisfies Spec n k. That is,
  every K4-free graph on n vertices has a triangle-free set of k+1 vertices: f₃,₄(n) ≥ k+1.
* `anchor_k3_yes`, `anchor_k3_no`: fix the threshold constant of `AlphaTriLe` on the triangle K₃
  (every 3-set of K₃ spans a triangle; the 2-set {0,1} does not), and `k3_fixture` pins K₃ itself.
  Without them, specification mutants that shift the threshold (k+1 to k, k+2, k-1, or ≤ to <) would
  still elaborate.
-/
namespace FincertDescent

/-! ## Label transpositions -/

def swp (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swp_spec (a b x : Nat) :
    (x = a ∧ swp a b x = b) ∨ (x ≠ a ∧ x = b ∧ swp a b x = a) ∨
      (x ≠ a ∧ x ≠ b ∧ swp a b x = x) := by
  by_cases h1 : x = a
  · subst h1
    left
    exact ⟨rfl, by simp [swp]⟩
  · by_cases h2 : x = b
    · subst h2
      right; left
      exact ⟨h1, rfl, by simp [swp, h1]⟩
    · right; right
      exact ⟨h1, h2, by simp [swp, h1, h2]⟩

theorem swp_fix {a b x : Nat} (hxa : x ≠ a) (hxb : x ≠ b) : swp a b x = x := by
  have := swp_spec a b x
  omega

theorem swp_left (a b : Nat) : swp a b a = b := by
  have := swp_spec a b a
  omega

theorem swp_right (a b : Nat) : swp a b b = a := by
  have := swp_spec a b b
  omega

theorem swp_lt {a b n x : Nat} (ha : a < n) (hb : b < n) (hx : x < n) : swp a b x < n := by
  have := swp_spec a b x
  omega

def relabel (G : Nat → Nat → Bool) (a b : Nat) : Nat → Nat → Bool :=
  fun i j => G (swp a b i) (swp a b j)

/-! ## Finite sums and degrees -/

def wsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wsum f k + f k

theorem wsum_congr (f g : Nat → Nat) : ∀ m, (∀ x, x < m → f x = g x) → wsum f m = wsum g m
  | 0, _ => rfl
  | m + 1, h => by
    show wsum f m + f m = wsum g m + g m
    rw [wsum_congr f g m (fun x hx => h x (by omega)), h m (by omega)]

theorem wsum_update (f g : Nat → Nat) (c : Nat) :
    ∀ m, c < m → (∀ x, x < m → x ≠ c → g x = f x) → wsum g m + f c = wsum f m + g c
  | 0, hc, _ => by omega
  | m + 1, hc, h => by
    show wsum g m + g m + f c = wsum f m + f m + g c
    by_cases hcm : c = m
    · have e := wsum_congr g f m (fun x hx => h x (by omega) (by omega))
      rw [e, hcm]
      omega
    · have ih := wsum_update f g c m (by omega) (fun x hx hxc => h x (by omega) hxc)
      have hm := h m (by omega) (fun e => hcm e.symm)
      omega

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

theorem wsum_swap (f : Nat → Nat) (a b m : Nat) (ha : a < m) (hb : b < m) :
    wsum (fun x => f (swp a b x)) m = wsum f m := by
  by_cases hab : a = b
  · apply wsum_congr
    intro x _
    show f (swp a b x) = f x
    have h := swp_spec a b x
    have e : swp a b x = x := by omega
    rw [e]
  · have e1 := wsum_update f (upd f a (f b)) a m ha (fun x _ hxa => by simp [upd, hxa])
    have e2 := wsum_update (upd f a (f b)) (fun x => f (swp a b x)) b m hb (fun x _ hxb => by
      show f (swp a b x) = upd f a (f b) x
      by_cases hxa : x = a
      · rw [hxa, swp_left]
        simp [upd]
      · rw [swp_fix hxa hxb]
        simp [upd, hxa])
    have h1 : upd f a (f b) a = f b := by simp [upd]
    have h2 : upd f a (f b) b = f b := by simp [upd]
    have h3 : swp a b b = a := swp_right a b
    simp only [h1, h2, h3] at e1 e2
    omega

def b2n (x : Bool) : Nat := if x then 1 else 0

theorem b2n_le (x : Bool) : b2n x ≤ 1 := by
  cases x <;> simp [b2n]

def deg (G : Nat → Nat → Bool) (n v : Nat) : Nat := wsum (fun j => b2n (G v j)) n

theorem deg_relabel (G : Nat → Nat → Bool) (a b n v : Nat) (ha : a < n) (hb : b < n) :
    deg (relabel G a b) n v = deg G n (swp a b v) := by
  show wsum (fun j => b2n (G (swp a b v) (swp a b j))) n = wsum (fun j => b2n (G (swp a b v) j)) n
  exact wsum_swap (fun j => b2n (G (swp a b v) j)) a b n ha hb

theorem wsum_le_pred (f : Nat → Nat) (h0 : f 0 = 0) (h1 : ∀ x, f x ≤ 1) :
    ∀ m, wsum f (m + 1) ≤ m
  | 0 => by
    show wsum f 0 + f 0 ≤ 0
    simp [wsum, h0]
  | m + 1 => by
    have ih := wsum_le_pred f h0 h1 m
    have hx := h1 (m + 1)
    show wsum f (m + 1) + f (m + 1) ≤ m + 1
    omega

theorem deg0_le (G : Nat → Nat → Bool) (m : Nat) (h : G 0 0 = false) : deg G (m + 1) 0 ≤ m :=
  wsum_le_pred (fun j => b2n (G 0 j)) (by simp [h, b2n]) (fun x => b2n_le (G 0 x)) m

theorem exists_min (f : Nat → Nat) : ∀ n, 0 < n → ∃ v, v < n ∧ ∀ w, w < n → f v ≤ f w
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
    by_cases hn : n = 0
    · refine ⟨0, by omega, fun w hw => ?_⟩
      have e : w = 0 := by omega
      subst e
      exact Nat.le_refl _
    · obtain ⟨v, hv, hmin⟩ := exists_min f n (by omega)
      by_cases hle : f v ≤ f n
      · refine ⟨v, by omega, fun w hw => ?_⟩
        by_cases hwn : w = n
        · subst hwn
          exact hle
        · exact hmin w (by omega)
      · refine ⟨n, by omega, fun w hw => ?_⟩
        by_cases hwn : w = n
        · subst hwn
          exact Nat.le_refl _
        · have := hmin w (by omega)
          omega

/-! ## The code (row-major, most significant bit first) -/

def fbAux : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, x :: xs => fbAux (2 * acc + x) xs

theorem fbAux_append : ∀ (p q : List Nat) (acc : Nat), fbAux acc (p ++ q) = fbAux (fbAux acc p) q
  | [], _, _ => rfl
  | x :: xs, q, acc => fbAux_append xs q (2 * acc + x)

def Bits : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ 1 ∧ Bits xs

theorem Bits_append : ∀ (p q : List Nat), Bits p → Bits q → Bits (p ++ q)
  | [], _, _, hq => hq
  | x :: xs, q, hp, hq => by
    simp only [List.cons_append, Bits] at hp ⊢
    exact ⟨hp.1, Bits_append xs q hp.2 hq⟩

/-- First-difference monotonicity: a strictly smaller accumulator stays strictly smaller when
both sides then read bit lists of the same length. -/
theorem fbAux_mono : ∀ (l1 l2 : List Nat) (a1 a2 : Nat),
    l1.length = l2.length → Bits l1 → Bits l2 → a1 < a2 → fbAux a1 l1 < fbAux a2 l2
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | x :: xs, y :: ys, a1, a2, hl, hb1, hb2, h => by
    simp only [Bits] at hb1 hb2
    have hx := hb1.1
    show fbAux (2 * a1 + x) xs < fbAux (2 * a2 + y) ys
    exact fbAux_mono xs ys (2 * a1 + x) (2 * a2 + y) (by simpa using hl) hb1.2 hb2.2 (by omega)

def rowFrom (G : Nat → Nat → Bool) (i : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | j, k + 1 => b2n (G i j) :: rowFrom G i (j + 1) k

theorem rowFrom_length (G : Nat → Nat → Bool) (i : Nat) : ∀ j k, (rowFrom G i j k).length = k
  | _, 0 => rfl
  | j, k + 1 => by simp [rowFrom, rowFrom_length G i (j + 1) k]

theorem rowFrom_bits (G : Nat → Nat → Bool) (i : Nat) : ∀ j k, Bits (rowFrom G i j k)
  | _, 0 => by simp only [rowFrom, Bits]
  | j, k + 1 => by
    simp only [rowFrom, Bits]
    exact ⟨b2n_le _, rowFrom_bits G i (j + 1) k⟩

theorem rowFrom_congr (G G' : Nat → Nat → Bool) (i : Nat) :
    ∀ j k, (∀ t, t < k → G i (j + t) = G' i (j + t)) → rowFrom G i j k = rowFrom G' i j k
  | _, 0, _ => rfl
  | j, k + 1, h => by
    simp only [rowFrom]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, rowFrom_congr G G' i (j + 1) k (fun t ht => by
      have e := h (t + 1) (by omega)
      rwa [show j + (t + 1) = j + 1 + t by omega] at e)]

theorem rowFrom_split (G : Nat → Nat → Bool) (i : Nat) : ∀ j k m,
    rowFrom G i j (k + (m + 1)) = rowFrom G i j k ++ (b2n (G i (j + k)) :: rowFrom G i (j + k + 1) m)
  | j, 0, m => by simp [rowFrom]
  | j, k + 1, m => by
    show b2n (G i j) :: rowFrom G i (j + 1) (k + 1 + m)
      = (b2n (G i j) :: rowFrom G i (j + 1) k) ++
          (b2n (G i (j + (k + 1))) :: rowFrom G i (j + (k + 1) + 1) m)
    rw [show k + 1 + m = k + (m + 1) by omega, rowFrom_split G i (j + 1) k m,
      show j + 1 + k = j + (k + 1) by omega]
    rfl

def rowsFrom (G : Nat → Nat → Bool) (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, c + 1 => rowFrom G i (i + 1) (n - 1 - i) ++ rowsFrom G n (i + 1) c

theorem rowsFrom_length (G G' : Nat → Nat → Bool) (n : Nat) :
    ∀ i c, (rowsFrom G n i c).length = (rowsFrom G' n i c).length
  | _, 0 => rfl
  | i, c + 1 => by
    simp only [rowsFrom, List.length_append, rowFrom_length, rowsFrom_length G G' n (i + 1) c]

theorem rowsFrom_bits (G : Nat → Nat → Bool) (n : Nat) : ∀ i c, Bits (rowsFrom G n i c)
  | _, 0 => by simp only [rowsFrom, Bits]
  | i, c + 1 => by
    simp only [rowsFrom]
    exact Bits_append _ _ (rowFrom_bits G i (i + 1) (n - 1 - i)) (rowsFrom_bits G n (i + 1) c)

def code (G : Nat → Nat → Bool) (n : Nat) : Nat := fbAux 0 (rowsFrom G n 0 n)

theorem code_decomp (H : Nat → Nat → Bool) (m a : Nat) (h1 : 1 ≤ a) (ham : a ≤ m) :
    code H (m + 1) = fbAux (2 * fbAux 0 (rowFrom H 0 1 (a - 1)) + b2n (H 0 a))
      (rowFrom H 0 (a + 1) (m - a) ++ rowsFrom H (m + 1) 1 m) := by
  unfold code
  show fbAux 0 (rowFrom H 0 1 (m + 1 - 1 - 0) ++ rowsFrom H (m + 1) 1 m) = _
  have hk : m + 1 - 1 - 0 = (a - 1) + ((m - a) + 1) := by omega
  rw [hk, rowFrom_split, List.append_assoc, fbAux_append (rowFrom H 0 1 (a - 1)) _ 0]
  have ha1 : 1 + (a - 1) = a := by omega
  rw [ha1]
  rfl

/-! ## Canonical forms -/

def MinDegAt0 (n : Nat) (G : Nat → Nat → Bool) : Prop := ∀ v, v < n → deg G n 0 ≤ deg G n v

def Canon (n : Nat) (G : Nat → Nat → Bool) : Prop :=
  ∀ a b, 1 ≤ a → a < n → 1 ≤ b → b < n → code G n ≤ code (relabel G a b) n

def Row0Suffix (n : Nat) (G : Nat → Nat → Bool) : Prop :=
  ∀ a b, 1 ≤ a → a < b → b < n → G 0 a = true → G 0 b = true

theorem minDeg_relabel (G : Nat → Nat → Bool) (n a b : Nat) (h1 : 1 ≤ a) (h2 : a < n)
    (h3 : 1 ≤ b) (h4 : b < n) (hm : MinDegAt0 n G) : MinDegAt0 n (relabel G a b) := by
  intro v hv
  rw [deg_relabel G a b n 0 h2 h4, deg_relabel G a b n v h2 h4]
  have h0 : swp a b 0 = 0 := swp_fix (by omega) (by omega)
  rw [h0]
  exact hm _ (swp_lt h2 h4 hv)

theorem exists_minDeg (n : Nat) (P : (Nat → Nat → Bool) → Prop)
    (hP : ∀ G a b, a < n → b < n → P G → P (relabel G a b)) (hn : 0 < n)
    (G : Nat → Nat → Bool) (hG : P G) : ∃ H, P H ∧ MinDegAt0 n H := by
  obtain ⟨v, hv, hmin⟩ := exists_min (fun v => deg G n v) n hn
  refine ⟨relabel G 0 v, hP G 0 v hn hv hG, ?_⟩
  intro w hw
  rw [deg_relabel G 0 v n 0 hn hv, deg_relabel G 0 v n w hn hv, swp_left]
  exact hmin _ (swp_lt hn hv hw)

/-- Descent: strict decrease of a natural number, so it terminates. Nothing is enumerated. -/
theorem descend (n : Nat) (Q : (Nat → Nat → Bool) → Prop)
    (hQ : ∀ G a b, 1 ≤ a → a < n → 1 ≤ b → b < n → Q G → Q (relabel G a b)) :
    ∀ k G, code G n ≤ k → Q G → ∃ H, Q H ∧ Canon n H := by
  intro k
  induction k with
  | zero =>
    intro G hk hq
    refine ⟨G, hq, ?_⟩
    intro _a _b _ _ _ _
    omega
  | succ k ih =>
    intro G hk hq
    rcases Classical.em (∃ a b, 1 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b < n ∧
        code (relabel G a b) n < code G n) with ⟨a, b, h1, h2, h3, h4, hlt⟩ | hno
    · exact ih (relabel G a b) (by omega) (hQ G a b h1 h2 h3 h4 hq)
    · refine ⟨G, hq, ?_⟩
      intro a b h1 h2 h3 h4
      exact Nat.le_of_not_lt (fun hlt => hno ⟨a, b, h1, h2, h3, h4, hlt⟩)

/-- In a canonical graph the neighbours of vertex 0 form a suffix of `[1,n)`. -/
theorem row0_suffix (G : Nat → Nat → Bool) (n : Nat) (hc : Canon n G) : Row0Suffix n G := by
  intro a b h1 hab hbn ha
  cases hgb : G 0 b with
  | true => rfl
  | false =>
    exfalso
    have hle := hc a b h1 (by omega) (by omega) hbn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have eG := code_decomp G m a h1 (by omega)
    have eH := code_decomp (relabel G a b) m a h1 (by omega)
    have hp : rowFrom (relabel G a b) 0 1 (a - 1) = rowFrom G 0 1 (a - 1) :=
      rowFrom_congr (relabel G a b) G 0 1 (a - 1) (fun t ht => by
        show G (swp a b 0) (swp a b (1 + t)) = G 0 (1 + t)
        rw [swp_fix (a := a) (b := b) (x := 0) (by omega) (by omega),
          swp_fix (a := a) (b := b) (x := 1 + t) (by omega) (by omega)])
    have e0 : relabel G a b 0 a = false := by
      show G (swp a b 0) (swp a b a) = false
      rw [swp_fix (a := a) (b := b) (x := 0) (by omega) (by omega), swp_left]
      exact hgb
    have hx' : b2n (relabel G a b 0 a) = 0 := by simp [e0, b2n]
    have hx : b2n (G 0 a) = 1 := by simp [ha, b2n]
    have hlen : (rowFrom (relabel G a b) 0 (a + 1) (m - a) ++ rowsFrom (relabel G a b) (m + 1) 1 m).length
        = (rowFrom G 0 (a + 1) (m - a) ++ rowsFrom G (m + 1) 1 m).length := by
      simp only [List.length_append, rowFrom_length, rowsFrom_length (relabel G a b) G (m + 1) 1 m]
    have hlt := fbAux_mono
      (rowFrom (relabel G a b) 0 (a + 1) (m - a) ++ rowsFrom (relabel G a b) (m + 1) 1 m)
      (rowFrom G 0 (a + 1) (m - a) ++ rowsFrom G (m + 1) 1 m)
      (2 * fbAux 0 (rowFrom G 0 1 (a - 1)) + 0) (2 * fbAux 0 (rowFrom G 0 1 (a - 1)) + 1) hlen
      (Bits_append _ _ (rowFrom_bits _ _ _ _) (rowsFrom_bits _ _ _ _))
      (Bits_append _ _ (rowFrom_bits _ _ _ _) (rowsFrom_bits _ _ _ _)) (by omega)
    rw [eH, hp, hx'] at hle
    rw [eG, hx] at hle
    omega

theorem canonical_form (n : Nat) (P : (Nat → Nat → Bool) → Prop)
    (hP : ∀ G a b, a < n → b < n → P G → P (relabel G a b)) (hn : 0 < n)
    (G : Nat → Nat → Bool) (hG : P G) :
    ∃ H, P H ∧ MinDegAt0 n H ∧ Canon n H ∧ Row0Suffix n H := by
  obtain ⟨H0, hp0, hm0⟩ := exists_minDeg n P hP hn G hG
  obtain ⟨H, ⟨hp, hm⟩, hc⟩ := descend n (fun H => P H ∧ MinDegAt0 n H)
    (fun G' a b h1 h2 h3 h4 hq => ⟨hP G' a b h2 h4 hq.1, minDeg_relabel G' n a b h1 h2 h3 h4 hq.2⟩)
    (code H0 n) H0 (Nat.le_refl _) ⟨hp0, hm0⟩
  exact ⟨H, hp, hm, hc, row0_suffix H n hc⟩

/-- Bridge: refuting every canonical delta-case refutes the claim. -/
theorem bridge (n : Nat) (P : (Nat → Nat → Bool) → Prop)
    (hP : ∀ G a b, a < n → b < n → P G → P (relabel G a b))
    (hirr : ∀ G, P G → G 0 0 = false) (hn : 0 < n)
    (href : ∀ δ, δ < n → ¬ ∃ H, P H ∧ MinDegAt0 n H ∧ deg H n 0 = δ ∧ Row0Suffix n H ∧ Canon n H) :
    ∀ G, ¬ P G := by
  intro G hG
  obtain ⟨H, hp, hm, hc, hr⟩ := canonical_form n P hP hn G hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd := deg0_le H m (hirr H hp)
  exact href (deg H (m + 1) 0) (by omega) ⟨H, hp, hm, rfl, hr, hc⟩


/-! ## Exact row-0 pattern (the CNF unit clauses) -/

theorem wsum_ge_ones (f : Nat → Nat) (v : Nat) :
    ∀ M, (∀ w, v ≤ w → w < M → 1 ≤ f w) → M - v ≤ wsum f M
  | 0, _ => by
    show 0 - v ≤ 0
    omega
  | M + 1, h => by
    have ih := wsum_ge_ones f v M (fun w h1 h2 => h w h1 (by omega))
    show M + 1 - v ≤ wsum f M + f M
    by_cases hvm : v ≤ M
    · have := h M hvm (by omega)
      omega
    · omega

theorem wsum_le_zeros (f : Nat → Nat) (v : Nat) (hz : ∀ w, w ≤ v → f w = 0) (h1 : ∀ x, f x ≤ 1) :
    ∀ M, wsum f M ≤ M - (v + 1)
  | 0 => by
    show 0 ≤ 0 - (v + 1)
    omega
  | M + 1 => by
    have ih := wsum_le_zeros f v hz h1 M
    show wsum f M + f M ≤ M + 1 - (v + 1)
    by_cases hm : M ≤ v
    · have := hz M hm
      omega
    · have := h1 M
      omega

theorem row0_exact (H : Nat → Nat → Bool) (m δ : Nat) (hirr : H 0 0 = false)
    (hs : Row0Suffix (m + 1) H) (hd : deg H (m + 1) 0 = δ) :
    ∀ v, 1 ≤ v → v ≤ m → (H 0 v = true ↔ m + 1 - δ ≤ v) := by
  intro v hv1 hvm
  have hdeg : deg H (m + 1) 0 = wsum (fun j => b2n (H 0 j)) (m + 1) := rfl
  constructor
  · intro hv
    have hall : ∀ w, v ≤ w → w < m + 1 → 1 ≤ b2n (H 0 w) := by
      intro w hw1 hw2
      by_cases hwv : w = v
      · rw [hwv, hv]
        simp [b2n]
      · have hw := hs v w hv1 (by omega) hw2 hv
        rw [hw]
        simp [b2n]
    have hge := wsum_ge_ones (fun j => b2n (H 0 j)) v (m + 1) hall
    omega
  · intro hv
    cases hb : H 0 v with
    | true => rfl
    | false =>
      exfalso
      have hz : ∀ w, w ≤ v → b2n (H 0 w) = 0 := by
        intro w hw
        cases hw' : H 0 w with
        | false => simp [b2n]
        | true =>
          exfalso
          by_cases hw0 : w = 0
          · rw [hw0, hirr] at hw'
            cases hw'
          · by_cases hwv : w = v
            · rw [hwv, hb] at hw'
              cases hw'
            · have h2 := hs w v (by omega) (by omega) (by omega) hw'
              rw [hb] at h2
              cases h2
      have hle := wsum_le_zeros (fun j => b2n (H 0 j)) v hz (fun x => b2n_le (H 0 x)) (m + 1)
      omega

/-! ## The f₃,₄ specification and its invariance -/

theorem swp_swp (a b x : Nat) : swp a b (swp a b x) = x := by
  have h1 := swp_spec a b x
  have h2 := swp_spec a b (swp a b x)
  omega

theorem swp_inj {a b x y : Nat} (h : swp a b x = swp a b y) : x = y := by
  have e := congrArg (swp a b) h
  rwa [swp_swp, swp_swp] at e

def Symm (n : Nat) (G : Nat → Nat → Bool) : Prop := ∀ i j, i < n → j < n → G i j = G j i

def Irr (n : Nat) (G : Nat → Nat → Bool) : Prop := ∀ i, i < n → G i i = false

def K4Free (n : Nat) (G : Nat → Nat → Bool) : Prop :=
  ∀ a b c d, a < n → b < n → c < n → d < n → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (G a b = true ∧ G a c = true ∧ G a d = true ∧ G b c = true ∧ G b d = true ∧ G c d = true)

def card (s : Nat → Bool) (n : Nat) : Nat := wsum (fun j => b2n (s j)) n

def AlphaTriLe (n k : Nat) (G : Nat → Nat → Bool) : Prop :=
  ∀ s : Nat → Bool, k + 1 ≤ card s n → ∃ a b c, a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    s a = true ∧ s b = true ∧ s c = true ∧ G a b = true ∧ G a c = true ∧ G b c = true

def Spec (n k : Nat) (G : Nat → Nat → Bool) : Prop :=
  Symm n G ∧ Irr n G ∧ K4Free n G ∧ AlphaTriLe n k G

theorem spec_relabel (n k : Nat) (G : Nat → Nat → Bool) (a b : Nat) (ha : a < n) (hb : b < n)
    (h : Spec n k G) : Spec n k (relabel G a b) := by
  obtain ⟨hS, hI, hK, hA⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    show G (swp a b i) (swp a b j) = G (swp a b j) (swp a b i)
    exact hS _ _ (swp_lt ha hb hi) (swp_lt ha hb hj)
  · intro i hi
    show G (swp a b i) (swp a b i) = false
    exact hI _ (swp_lt ha hb hi)
  · intro x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw hall
    exact hK (swp a b x) (swp a b y) (swp a b z) (swp a b w)
      (swp_lt ha hb hx) (swp_lt ha hb hy) (swp_lt ha hb hz) (swp_lt ha hb hw)
      (fun e => hxy (swp_inj e)) (fun e => hxz (swp_inj e)) (fun e => hxw (swp_inj e))
      (fun e => hyz (swp_inj e)) (fun e => hyw (swp_inj e)) (fun e => hzw (swp_inj e)) hall
  · intro s hs
    have hc : card (fun j => s (swp a b j)) n = card s n :=
      wsum_swap (fun j => b2n (s j)) a b n ha hb
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, sx, sy, sz, gxy, gxz, gyz⟩ :=
      hA (fun j => s (swp a b j)) (by rw [hc]; exact hs)
    refine ⟨swp a b x, swp a b y, swp a b z, swp_lt ha hb hx, swp_lt ha hb hy, swp_lt ha hb hz,
      fun e => hxy (swp_inj e), fun e => hxz (swp_inj e), fun e => hyz (swp_inj e), sx, sy, sz, ?_, ?_, ?_⟩
    · show G (swp a b (swp a b x)) (swp a b (swp a b y)) = true
      rw [swp_swp, swp_swp]
      exact gxy
    · show G (swp a b (swp a b x)) (swp a b (swp a b z)) = true
      rw [swp_swp, swp_swp]
      exact gxz
    · show G (swp a b (swp a b y)) (swp a b (swp a b z)) = true
      rw [swp_swp, swp_swp]
      exact gyz

/-! ## Cubes: MSB-first value of the declared split bits -/

theorem fbAux_lt : ∀ (L : List Nat) (acc : Nat), Bits L → fbAux acc L < (acc + 1) * 2 ^ L.length
  | [], acc, _ => by
    show acc < (acc + 1) * 2 ^ 0
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_succ_self acc
  | x :: xs, acc, hb => by
    simp only [Bits] at hb
    have ih := fbAux_lt xs (2 * acc + x) hb.2
    have hx := hb.1
    show fbAux (2 * acc + x) xs < (acc + 1) * 2 ^ (xs.length + 1)
    have e : (acc + 1) * 2 ^ (xs.length + 1) = (2 * acc + 2) * 2 ^ xs.length := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, ← Nat.mul_assoc]
      congr 1
      omega
    have hle : (2 * acc + x + 1) * 2 ^ xs.length ≤ (2 * acc + 2) * 2 ^ xs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [e]
    exact Nat.lt_of_lt_of_le ih hle

theorem bits_map (H : Nat → Nat → Bool) : ∀ pos : List (Nat × Nat), Bits (pos.map (fun p => b2n (H p.1 p.2)))
  | [] => by simp only [List.map_nil, Bits]
  | _ :: ps => by
    simp only [List.map_cons, Bits]
    exact ⟨b2n_le _, bits_map H ps⟩

def cubeVal (pos : List (Nat × Nat)) (H : Nat → Nat → Bool) : Nat :=
  fbAux 0 (pos.map (fun p => b2n (H p.1 p.2)))

theorem cubeVal_lt (pos : List (Nat × Nat)) (H : Nat → Nat → Bool) : cubeVal pos H < 2 ^ pos.length := by
  have h := fbAux_lt (pos.map (fun p => b2n (H p.1 p.2))) 0 (bits_map H pos)
  simp only [List.length_map, Nat.zero_add, Nat.one_mul] at h
  exact h

/-! ## The f₃,₄ bridge -/

def Row0Exact (n δ : Nat) (H : Nat → Nat → Bool) : Prop :=
  ∀ v, 1 ≤ v → v < n → (H 0 v = true ↔ n - δ ≤ v)

/-- If every canonical (δ, cube) case is refuted, then no graph on `[n]` satisfies `Spec n k`. That is,
every K4-free graph on n vertices has a triangle-free set of k+1 vertices. -/
theorem f34_bridge (n k : Nat) (pos : List (Nat × Nat)) (hn : 0 < n)
    (href : ∀ δ, δ < n → ∀ c, c < 2 ^ pos.length →
      ¬ ∃ H, Spec n k H ∧ MinDegAt0 n H ∧ deg H n 0 = δ ∧ Row0Exact n δ H ∧ Canon n H ∧ cubeVal pos H = c) :
    ∀ G, ¬ Spec n k G := by
  intro G hG
  obtain ⟨H, hp, hm, hc, hr⟩ :=
    canonical_form n (Spec n k) (fun G' a b ha hb h => spec_relabel n k G' a b ha hb h) hn G hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hirr : H 0 0 = false := hp.2.1 0 (by omega)
  have hd := deg0_le H m hirr
  have hx := row0_exact H m (deg H (m + 1) 0) hirr hr rfl
  exact href (deg H (m + 1) 0) (by omega) (cubeVal pos H) (cubeVal_lt pos H)
    ⟨H, hp, hm, rfl, fun v h1 h2 => hx v h1 (by omega), hc, rfl⟩

/-! ## Threshold anchors: pin the constant of `AlphaTriLe` -/

def K3 : Nat → Nat → Bool := fun i j => decide (i < 3 ∧ j < 3 ∧ i ≠ j)

/-- Pins the test graph: exactly the pairs of distinct vertices below 3 are edges. -/
theorem k3_fixture : K3 0 0 = false ∧ K3 0 1 = true ∧ K3 0 2 = true ∧ K3 1 2 = true ∧
    K3 2 0 = true ∧ K3 0 3 = false ∧ K3 3 0 = false := by decide

/-- In the triangle K₃ every set of 3 = 2 + 1 vertices spans a triangle. -/
theorem anchor_k3_yes : AlphaTriLe 3 2 K3 := by
  intro s hs
  have hs' : 2 + 1 ≤ wsum (fun j => b2n (s j)) 0 + b2n (s 0) + b2n (s 1) + b2n (s 2) := hs
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
    simp [wsum, b2n, h0, h1, h2] at hs' <;>
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      h0, h1, h2, by decide, by decide, by decide⟩

/-- In K₃ the set {0,1} of 2 = 1 + 1 vertices spans no triangle. -/
theorem anchor_k3_no : ¬ AlphaTriLe 3 1 K3 := by
  intro h
  obtain ⟨a, b, c, _, _, _, hab, hac, hbc, sa, sb, sc, _, _, _⟩ :=
    h (fun j => decide (j < 2)) (show 1 + 1 ≤ card (fun j => decide (j < 2)) 3 by decide)
  have ha2 : a < 2 := of_decide_eq_true sa
  have hb2 : b < 2 := of_decide_eq_true sb
  have hc2 : c < 2 := of_decide_eq_true sc
  omega

end FincertDescent

#print axioms FincertDescent.wsum_swap
#print axioms FincertDescent.deg_relabel
#print axioms FincertDescent.descend
#print axioms FincertDescent.row0_suffix
#print axioms FincertDescent.canonical_form
#print axioms FincertDescent.bridge
#print axioms FincertDescent.row0_exact
#print axioms FincertDescent.spec_relabel
#print axioms FincertDescent.cubeVal_lt
#print axioms FincertDescent.f34_bridge
#print axioms FincertDescent.anchor_k3_yes
#print axioms FincertDescent.anchor_k3_no
#print axioms FincertDescent.k3_fixture
