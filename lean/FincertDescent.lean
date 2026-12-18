/-!
# FincertDescent: certified symmetry breaking for finite graph claims (transposition descent)

Pure Lean 4 core (no imports, no Mathlib). Standard axioms only.

A graph is an adjacency function `G : Nat → Nat → Bool` on vertices `0..n-1`.
`code G n` reads the bits of the pairs `(i,j)`, `i < j < n`, in row-major order, most significant
first. This is the same order in which the companion SAT encoder compares bit vectors.

Main results:
* `canonical_form`: every relabelling-invariant property P that holds for some graph also
  holds for a graph H with vertex 0 of minimum degree, `code H ≤ code (relabel H a b)` for all
  `a, b ∈ [1,n)`, and the neighbours of 0 forming a suffix of `[1,n)`.
* `bridge`: if for every `δ < n` no such canonical H with `deg H 0 = δ` satisfies P,
  then no graph satisfies P. (The CNF cases refute exactly these canonical cases; the CNF to
  predicate fidelity is the documented trusted item, cross-checked by two encoders.)

The proof is descent on a natural number. Nothing is enumerated.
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

end FincertDescent

#print axioms FincertDescent.wsum_swap
#print axioms FincertDescent.deg_relabel
#print axioms FincertDescent.descend
#print axioms FincertDescent.row0_suffix
#print axioms FincertDescent.canonical_form
#print axioms FincertDescent.bridge
