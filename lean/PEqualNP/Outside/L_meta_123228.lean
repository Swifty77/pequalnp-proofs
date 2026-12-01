import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123228

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def m0 : Nat := 0x4444444444444444
def s0 : List Nat := [289360691352306692, 19140590478557252, 75058848482372, 1145324612]
def g0 : Nat := 0x4044404044444
def bds0 : List (Nat × List Nat × Nat × Nat) := []
theorem known0 : KnownBin bds0 := by intro b hb; simp [bds0] at hb
theorem sub0 : ∀ b ∈ bds0, m0 &&& b.1 = b.1 := by intro b hb; simp [bds0] at hb
theorem goals0 : ∀ b ∈ bds0, canon b.1 g0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds0] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData0 : Nat := 0x1b6c86a33194c80f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData0 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData0 : Nat := (Nat.lor (Nat.shiftLeft 0xb2 64) 0x5935b2a73294c80f)
def forest0 : Nat → Nat × Nat := unpackForestF forestData0 3 6
def links0 : Nat → Nat → Option Nat := unpackLinksF indexData0 linkData0 6 3 6 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots0 : dagCheckRootsF m0 g0 bds0 (dagRefF 7 (dagTraceF m0 s0 4 forest0) links0 0) s0 4 = true := by decide +kernel
def node0 : Nat → Bool := dagCheckNodeF m0 g0 bds0 7 (dagTraceF m0 s0 4 forest0) links0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block0_0 : treeBlockF 0 7 node0 = true := by decide +kernel
theorem blocks0_7 : ∀ i, 0 ≤ i → i < 7 → node0 i = true := fun _ h1 h2 => treeBlockF_at block0_0 h1 h2
theorem lb0 : LowerBin m0 s0 g0 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known0 sub0 goals0 roots0 blocks0_7

def m1 : Nat := 0xcc00cc00cc00cc00
def s1 : List Nat := [4899991162510656512, 864704322795998208, 224300372118528, 3422604288]
def g1 : Nat := 0x4000400cc00
def bds1 : List (Nat × List Nat × Nat × Nat) := []
theorem known1 : KnownBin bds1 := by intro b hb; simp [bds1] at hb
theorem sub1 : ∀ b ∈ bds1, m1 &&& b.1 = b.1 := by intro b hb; simp [bds1] at hb
theorem goals1 : ∀ b ∈ bds1, canon b.1 g1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds1] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData1 : Nat := (Nat.lor (Nat.shiftLeft 0x18fac78 64) 0x63931918c4c6000f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData1 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData1 : Nat := (Nat.lor (Nat.shiftLeft 0xb1e58f347d 64) 0x23971928c4c6000f)
def forest1 : Nat → Nat × Nat := unpackForestF forestData1 3 10
def links1 : Nat → Nat → Option Nat := unpackLinksF indexData1 linkData1 6 3 10 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots1 : dagCheckRootsF m1 g1 bds1 (dagRefF 7 (dagTraceF m1 s1 4 forest1) links1 0) s1 4 = true := by decide +kernel
def node1 : Nat → Bool := dagCheckNodeF m1 g1 bds1 7 (dagTraceF m1 s1 4 forest1) links1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block1_0 : treeBlockF 0 7 node1 = true := by decide +kernel
theorem blocks1_7 : ∀ i, 0 ≤ i → i < 7 → node1 i = true := fun _ h1 h2 => treeBlockF_at block1_0 h1 h2
theorem lb1 : LowerBin m1 s1 g1 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known1 sub1 goals1 roots1 blocks1_7

def m2 : Nat := 0xcccccccc00000000
def s2 : List Nat := [4919131751843889152, 868082073854803968, 57421771422302208, 225176545394688]
def g2 : Nat := 0xc044c00000000
def bds2 : List (Nat × List Nat × Nat × Nat) := []
theorem known2 : KnownBin bds2 := by intro b hb; simp [bds2] at hb
theorem sub2 : ∀ b ∈ bds2, m2 &&& b.1 = b.1 := by intro b hb; simp [bds2] at hb
theorem goals2 : ∀ b ∈ bds2, canon b.1 g2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds2] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData2 : Nat := 0x1fab879391c4e00f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData2 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData2 : Nat := (Nat.lor (Nat.shiftLeft 0xb1e507307d 64) 0x3961920c486000f)
def forest2 : Nat → Nat × Nat := unpackForestF forestData2 3 6
def links2 : Nat → Nat → Option Nat := unpackLinksF indexData2 linkData2 6 3 10 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots2 : dagCheckRootsF m2 g2 bds2 (dagRefF 7 (dagTraceF m2 s2 4 forest2) links2 0) s2 4 = true := by decide +kernel
def node2 : Nat → Bool := dagCheckNodeF m2 g2 bds2 7 (dagTraceF m2 s2 4 forest2) links2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block2_0 : treeBlockF 0 7 node2 = true := by decide +kernel
theorem blocks2_7 : ∀ i, 0 ≤ i → i < 7 → node2 i = true := fun _ h1 h2 => treeBlockF_at block2_0 h1 h2
theorem lb2 : LowerBin m2 s2 g2 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known2 sub2 goals2 roots2 blocks2_7

def m3 : Nat := 0xc0c0c0c0c0c0c0c
def s3 : List Nat := [289360691352306692, 3377751260921868, 13245679143948, 202116108]
def g3 : Nat := 0xc040c040c0c0c
def bds3 : List (Nat × List Nat × Nat × Nat) := []
theorem known3 : KnownBin bds3 := by intro b hb; simp [bds3] at hb
theorem sub3 : ∀ b ∈ bds3, m3 &&& b.1 = b.1 := by intro b hb; simp [bds3] at hb
theorem goals3 : ∀ b ∈ bds3, canon b.1 g3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds3] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData3 : Nat := (Nat.lor (Nat.shiftLeft 0xc7a63529564d0a4c 64) 0x42a49a205084c00f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData3 : Nat := (Nat.lor (Nat.shiftLeft 0x1a2d 64) 0x58b12a44890e8701)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x19243091934205 64) 0xd34205263d88d5d) 64) 0x2a549902a109800f)
def forest3 : Nat → Nat × Nat := unpackForestF forestData3 3 10
def links3 : Nat → Nat → Option Nat := unpackLinksF indexData3 linkData3 7 3 10 4 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots3 : dagCheckRootsF m3 g3 bds3 (dagRefF 10 (dagTraceF m3 s3 4 forest3) links3 0) s3 4 = true := by decide +kernel
def node3 : Nat → Bool := dagCheckNodeF m3 g3 bds3 10 (dagTraceF m3 s3 4 forest3) links3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block3_0 : treeBlockF 0 10 node3 = true := by decide +kernel
theorem blocks3_10 : ∀ i, 0 ≤ i → i < 10 → node3 i = true := fun _ h1 h2 => treeBlockF_at block3_0 h1 h2
theorem lb3 : LowerBin m3 s3 g3 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known3 sub3 goals3 roots3 blocks3_10

def m4 : Nat := 0xcccccccccccccccc
def s4 : List Nat := [4919131752989213764, 868082074056920076, 57421771435671756, 225176545447116, 3435973836]
def g4 : Nat := 0xc044c040ccccc
def bds4 : List (Nat × List Nat × Nat × Nat) := [(m0, s0, 5, g0), (m1, s1, 5, g1), (m2, s2, 5, g2), (m3, s3, 5, g3)]
theorem known4 : KnownBin bds4 := by
  intro b hb; simp only [bds4, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact lb0
  · exact lb1
  · exact lb2
  · exact lb3
theorem sub4 : ∀ b ∈ bds4, m4 &&& b.1 = b.1 := by
  intro b hb; simp only [bds4, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
theorem goals4 : ∀ b ∈ bds4, canon b.1 g4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds4, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3523 64) 0x5d44e7603cd44d75) 128) (Nat.lor (Nat.shiftLeft 0x3502d0f2349c852 64) 0x7304cc8517204502)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x93edb5eb6d4ada5e 64) 0xb64e6eb50ba0f2d9) 128) (Nat.lor (Nat.shiftLeft 0x35b60d40a3faed26 64) 0xba45ae114094faa9))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x127c519ed76795d9 64) 0xe53a79369e054094) 128) (Nat.lor (Nat.shiftLeft 0x394d7a5352948d65 64) 0x35024fe115e8c4d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x230148454a114d84 64) 0x4da1015024cddb4e) 128) (Nat.lor (Nat.shiftLeft 0x76579d95276539d9 64) 0x4276054092b68d79)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa35268d39a342684 64) 0xa5a03d0249d63515) 128) (Nat.lor (Nat.shiftLeft 0x8d25625d58915615 64) 0xd5852561450213d2)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb5e4ad492a354a53 64) 0x529394a4d4083f38) 128) (Nat.lor (Nat.shiftLeft 0xd78e35238d38e342 64) 0x38938e13d384c4e1))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x250209c915e24548 64) 0x914e24508913a244) 128) (Nat.lor (Nat.shiftLeft 0xd8905e2413890360 64) 0x207c125e1e4f0125)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9049481251049405 64) 0x35c049381242048e) 128) (Nat.lor (Nat.shiftLeft 0x82b500ad00123606 64) 0x940101e0205c001f)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xac0ac0ac0aa2aa0a 64) 0xaa00a00a009f19f) 64) 0x94b940940940940) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94094092292087b8 64) 0x708708707e97e07d) 64) 0x17d07d07d07d07d0)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x73a7307307307306 64) 0xa96a06a06a068268) 64) 0x680680608600600) 128) (Nat.lor (Nat.shiftLeft 0x6006006006005795 64) 0x7057057057057057))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e94e04e04e04e0 64) 0x4e04e04e042c4204) 64) 0x2042042042042038) 128) (Nat.lor (Nat.shiftLeft 0xa380380380380380 64) 0x3803803802db2d02)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd02d02d02d02d02d 64) 0x2d02d022b211210) 64) 0x2012001f11e11e01) 128) (Nat.lor (Nat.shiftLeft 0xd11d01d01d01d01b 64) 0x21b01a10fb01e001))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaa5436 64) 0x3cc28f77235a854) 128) (Nat.lor (Nat.shiftLeft 0x6613dda4e759358a 64) 0x4c5905d520f75035)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc1334349c2d0702 64) 0x3ea6545c94dce527) 64) 0x29457c505805d461)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x372045bcd42e83cc 64) 0x4d7b0b52c0979b93) 64) 0xdbe4e6e135784c60) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x129420f6d8353e09 64) 0x6945db2d26634172) 64) 0x936c245a4545705d))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20136b845aa912a4 64) 0x51a6d76925da4576) 64) 0x894e8a509f13aa04) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd8c81d9e0566b5e9 64) 0x8d4a234d6e8f65a3) 64) 0x588505384d120f65)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x358e4d230148893 64) 0x6415e8a54a214d78) 64) 0x4ea19362e0761015) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80d39aa357e579f1 64) 0x527a539e1426a4d4) 64) 0xb01d76055cb5e70d)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49bb4e6cd09aa3e6 64) 0xa4a5a03d080d4e02) 64) 0x564d458b4952d058) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25d469357a455c57 64) 0x4814d5a525614532) 64) 0x504a01e54d794b52)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x428f542354e53449 64) 0x3d4c4e529352e4c4) 64) 0x981e46d79135242d) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3903423e938f13d2 64) 0xc4e421353a4c4e12) 64) 0x524078d15e32548c))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14e2e508b13a2a4d 64) 0x8a05e26138903604) 64) 0x9810161f170793c) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60f0182e14d7033 64) 0x500ad001a5020978) 64) 0x72591a9486251169)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x404a4e109083a3a0 64) 0x88d8102e0407b4b4) 64) 0x3c693ed23fac53e7) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x143924fe0933744a 64) 0xd99275613d203f36) 64) 0x9c881f0205c001f)))))
def forest4 : Nat → Nat × Nat := unpackForestF forestData4 7 11
def links4 : Nat → Nat → Option Nat := unpackLinksF indexData4 linkData4 12 4 11 7 5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots4 : dagCheckRootsF m4 g4 bds4 (dagRefF 111 (dagTraceF m4 s4 7 forest4) links4 0) s4 7 = true := by decide +kernel
def node4 : Nat → Bool := dagCheckNodeF m4 g4 bds4 111 (dagTraceF m4 s4 7 forest4) links4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_0 : treeBlockF 0 12 node4 = true := by decide +kernel
theorem blocks4_12 : ∀ i, 0 ≤ i → i < 12 → node4 i = true := fun _ h1 h2 => treeBlockF_at block4_0 h1 h2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_12 : treeBlockF 12 24 node4 = true := by decide +kernel
theorem blocks4_24 : ∀ i, 0 ≤ i → i < 24 → node4 i = true := block_join blocks4_12 (fun _ h1 h2 => treeBlockF_at block4_12 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_24 : treeBlockF 24 36 node4 = true := by decide +kernel
theorem blocks4_36 : ∀ i, 0 ≤ i → i < 36 → node4 i = true := block_join blocks4_24 (fun _ h1 h2 => treeBlockF_at block4_24 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_36 : treeBlockF 36 48 node4 = true := by decide +kernel
theorem blocks4_48 : ∀ i, 0 ≤ i → i < 48 → node4 i = true := block_join blocks4_36 (fun _ h1 h2 => treeBlockF_at block4_36 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_48 : treeBlockF 48 60 node4 = true := by decide +kernel
theorem blocks4_60 : ∀ i, 0 ≤ i → i < 60 → node4 i = true := block_join blocks4_48 (fun _ h1 h2 => treeBlockF_at block4_48 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_60 : treeBlockF 60 72 node4 = true := by decide +kernel
theorem blocks4_72 : ∀ i, 0 ≤ i → i < 72 → node4 i = true := block_join blocks4_60 (fun _ h1 h2 => treeBlockF_at block4_60 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_72 : treeBlockF 72 84 node4 = true := by decide +kernel
theorem blocks4_84 : ∀ i, 0 ≤ i → i < 84 → node4 i = true := block_join blocks4_72 (fun _ h1 h2 => treeBlockF_at block4_72 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_84 : treeBlockF 84 96 node4 = true := by decide +kernel
theorem blocks4_96 : ∀ i, 0 ≤ i → i < 96 → node4 i = true := block_join blocks4_84 (fun _ h1 h2 => treeBlockF_at block4_84 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_96 : treeBlockF 96 108 node4 = true := by decide +kernel
theorem blocks4_108 : ∀ i, 0 ≤ i → i < 108 → node4 i = true := block_join blocks4_96 (fun _ h1 h2 => treeBlockF_at block4_96 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block4_108 : treeBlockF 108 111 node4 = true := by decide +kernel
theorem blocks4_111 : ∀ i, 0 ≤ i → i < 111 → node4 i = true := block_join blocks4_108 (fun _ h1 h2 => treeBlockF_at block4_108 h1 h2)
theorem lb4 : LowerBin m4 s4 g4 8 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known4 sub4 goals4 roots4 blocks4_111

def m5 : Nat := 0xf000f000f000f00
def s5 : List Nat := [360293467831665920, 216176080698999552, 16492674420480, 251662080]
def g5 : Nat := 0x100070005000f00
def bds5 : List (Nat × List Nat × Nat × Nat) := []
theorem known5 : KnownBin bds5 := by intro b hb; simp [bds5] at hb
theorem sub5 : ∀ b ∈ bds5, m5 &&& b.1 = b.1 := by intro b hb; simp [bds5] at hb
theorem goals5 : ∀ b ∈ bds5, canon b.1 g5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds5] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData5 : Nat := 0x1b6c86a33194c80f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData5 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData5 : Nat := (Nat.lor (Nat.shiftLeft 0xb2 64) 0x5935b2a73294c80f)
def forest5 : Nat → Nat × Nat := unpackForestF forestData5 3 6
def links5 : Nat → Nat → Option Nat := unpackLinksF indexData5 linkData5 6 3 6 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots5 : dagCheckRootsF m5 g5 bds5 (dagRefF 7 (dagTraceF m5 s5 4 forest5) links5 0) s5 4 = true := by decide +kernel
def node5 : Nat → Bool := dagCheckNodeF m5 g5 bds5 7 (dagTraceF m5 s5 4 forest5) links5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block5_0 : treeBlockF 0 7 node5 = true := by decide +kernel
theorem blocks5_7 : ∀ i, 0 ≤ i → i < 7 → node5 i = true := fun _ h1 h2 => treeBlockF_at block5_0 h1 h2
theorem lb5 : LowerBin m5 s5 g5 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known5 sub5 goals5 roots5 blocks5_7

def m6 : Nat := 0xff00ff0000000000
def s6 : List Nat := [6124988951712235520, 3674993371027341312, 1080880403243335680, 280375465082880]
def g6 : Nat := 0x1100170000000000
def bds6 : List (Nat × List Nat × Nat × Nat) := []
theorem known6 : KnownBin bds6 := by intro b hb; simp [bds6] at hb
theorem sub6 : ∀ b ∈ bds6, m6 &&& b.1 = b.1 := by intro b hb; simp [bds6] at hb
theorem goals6 : ∀ b ∈ bds6, canon b.1 g6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds6] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData6 : Nat := 0x3ebc393231300f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData6 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData6 : Nat := 0xbcbcde997251300f
def forest6 : Nat → Nat × Nat := unpackForestF forestData6 3 5
def links6 : Nat → Nat → Option Nat := unpackLinksF indexData6 linkData6 6 3 5 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots6 : dagCheckRootsF m6 g6 bds6 (dagRefF 7 (dagTraceF m6 s6 4 forest6) links6 0) s6 4 = true := by decide +kernel
def node6 : Nat → Bool := dagCheckNodeF m6 g6 bds6 7 (dagTraceF m6 s6 4 forest6) links6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block6_0 : treeBlockF 0 7 node6 = true := by decide +kernel
theorem blocks6_7 : ∀ i, 0 ≤ i → i < 7 → node6 i = true := fun _ h1 h2 => treeBlockF_at block6_0 h1 h2
theorem lb6 : LowerBin m6 s6 g6 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known6 sub6 goals6 roots6 blocks6_7

def m7 : Nat := 0x5500550055005500
def s7 : List Nat := [1224997790627664128, 360293467831665920, 93458488382720, 1426085120]
def g7 : Nat := 0x1100150015005500
def bds7 : List (Nat × List Nat × Nat × Nat) := []
theorem known7 : KnownBin bds7 := by intro b hb; simp [bds7] at hb
theorem sub7 : ∀ b ∈ bds7, m7 &&& b.1 = b.1 := by intro b hb; simp [bds7] at hb
theorem goals7 : ∀ b ∈ bds7, canon b.1 g7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds7] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData7 : Nat := (Nat.lor (Nat.shiftLeft 0xc7463629d6490a6c 64) 0x43a492209086c00f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData7 : Nat := (Nat.lor (Nat.shiftLeft 0x1a2d 64) 0x58b12a44890e8701)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x19243091924209 64) 0xd24209263a88d9d) 64) 0x3a54d903a10d800f)
def forest7 : Nat → Nat × Nat := unpackForestF forestData7 3 10
def links7 : Nat → Nat → Option Nat := unpackLinksF indexData7 linkData7 7 3 10 4 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots7 : dagCheckRootsF m7 g7 bds7 (dagRefF 10 (dagTraceF m7 s7 4 forest7) links7 0) s7 4 = true := by decide +kernel
def node7 : Nat → Bool := dagCheckNodeF m7 g7 bds7 10 (dagTraceF m7 s7 4 forest7) links7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block7_0 : treeBlockF 0 10 node7 = true := by decide +kernel
theorem blocks7_10 : ∀ i, 0 ≤ i → i < 10 → node7 i = true := fun _ h1 h2 => treeBlockF_at block7_0 h1 h2
theorem lb7 : LowerBin m7 s7 g7 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known7 sub7 goals7 roots7 blocks7_10

def m8 : Nat := 0xff00ff00ff00ff00
def s8 : List Nat := [6124988953138320640, 3674993371882992384, 1080880403494997760, 280375465148160, 4278255360]
def g8 : Nat := 0x110017001500ff00
def bds8 : List (Nat × List Nat × Nat × Nat) := [(m5, s5, 5, g5), (m1, s1, 5, g1), (m6, s6, 5, g6), (m7, s7, 5, g7)]
theorem known8 : KnownBin bds8 := by
  intro b hb; simp only [bds8, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact lb5
  · exact lb1
  · exact lb6
  · exact lb7
theorem sub8 : ∀ b ∈ bds8, m8 &&& b.1 = b.1 := by
  intro b hb; simp only [bds8, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
theorem goals8 : ∀ b ∈ bds8, canon b.1 g8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds8, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34a4 64) 0x9d25275a40d61334) 128) (Nat.lor (Nat.shiftLeft 0x945d21140b4fc691 64) 0xb1929ca0b31925c6)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940a43b717ada5e 64) 0xb694ad929ba0b2d9) 128) (Nat.lor (Nat.shiftLeft 0x25b60940a3baed16 64) 0xba49ae114094fa45))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x769146a44fa90150 64) 0x250e645e9857a615) 128) (Nat.lor (Nat.shiftLeft 0x2984fa6015024ee3 64) 0x45e8d14a32418c4e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6304d024de025e80 64) 0x94a024a8091a0025) 128) (Nat.lor (Nat.shiftLeft 0x24bdf23468d49a3 64) 0x4a68579c94472051)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa15268529a146684 64) 0xf5a0150248d73455) 128) (Nat.lor (Nat.shiftLeft 0xc925715d5c525714 64) 0x50213d345e4d1493)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x35e4c905314d4c50 64) 0x53135020dce35238) 128) (Nat.lor (Nat.shiftLeft 0xd28e25e38948e24a 64) 0x38918e13d384a4e1))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25020bc915e24548 64) 0x914a24518913e244) 128) (Nat.lor (Nat.shiftLeft 0xc8905e24118903e0 64) 0x207c824804978125)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2049285c50169001 64) 0x246048f8413c048e) 128) (Nat.lor (Nat.shiftLeft 0x41232048c4123006 64) 0x8c0101e0205c001f)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xac0ac0ac0ac0aa2a 64) 0xa09fb9f09f09f09d) 64) 0x29d093a930930930) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x93093092192087b8 64) 0x708708707e97e07e) 64) 0x7e07e0768760760)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7607607606d96d06 64) 0xd06d06d06d064964) 64) 0x6406406406405b9) 128) (Nat.lor (Nat.shiftLeft 0x5b05a15a05a05a05 64) 0xa058258058058058))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4ea4e04e04e04e0 64) 0x4e044a4404404404) 64) 0x4044044044039b39) 128) (Nat.lor (Nat.shiftLeft 0x390390390390390 64) 0x3903903902dc2d02)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd02d02d02d02d02d 64) 0x2d02d022b220211) 64) 0x2102102102101f21) 128) (Nat.lor (Nat.shiftLeft 0xe11e01d11d01c11b 64) 0x11b01a10fb01e001))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd89035 64) 0x84cdc926fa41c28e) 128) (Nat.lor (Nat.shiftLeft 0x6514dda52751459c 64) 0x5068139581374845)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x540d5f130ca0b2fa 64) 0x4ace919e931864b7) 64) 0x3129c8495c121480)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5082dc6096e82cc 64) 0x317b025ebe949e13) 64) 0x1844b6f129b8495b) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x921460f5002db609 64) 0x6ac5d94d36cb45b0) 64) 0x9261a41aa545805d))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e136b845aa976a9 64) 0x5d9c52aa146a64f9) 64) 0xc132320769015a11) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7a3a459e57a71528 64) 0xe516693e6e4c8c01) 64) 0xd98056545e9314a3)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb4e8492642418e4e 64) 0x6304d14115303588) 64) 0x97a1a528492a0a46) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6a8f5a9313c0f448 64) 0x2d80095f23474511) 64) 0xc8147ad49e34a6a8)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5d95e70549b94a6 64) 0xc519a93d2a075a01) 64) 0x558d359345629250) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa4160574794d5e52 64) 0x5714532504a01e59) 64) 0x1795c5254d790249)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x52905414d3052451 64) 0x454e505313526079) 64) 0x235246d29125e429) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49024a3e918f13d1 64) 0x24b4e92938494a92) 64) 0x124078d15e32548c))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14a2e518b13e2a4c 64) 0x8a05e26118903e04) 64) 0x981016209206450) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x16900423c104f018 64) 0x3c060b81a301e978) 64) 0x72521a9285246128)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf83a390c8c82a310 64) 0x88c0102e0407b434) 64) 0xfc490ed23bac53e8) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x943964ee29377e4b 64) 0xd99235a13d283736) 64) 0xbc881f0205c001f)))))
def forest8 : Nat → Nat × Nat := unpackForestF forestData8 7 11
def links8 : Nat → Nat → Option Nat := unpackLinksF indexData8 linkData8 12 4 11 7 5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots8 : dagCheckRootsF m8 g8 bds8 (dagRefF 111 (dagTraceF m8 s8 7 forest8) links8 0) s8 7 = true := by decide +kernel
def node8 : Nat → Bool := dagCheckNodeF m8 g8 bds8 111 (dagTraceF m8 s8 7 forest8) links8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_0 : treeBlockF 0 12 node8 = true := by decide +kernel
theorem blocks8_12 : ∀ i, 0 ≤ i → i < 12 → node8 i = true := fun _ h1 h2 => treeBlockF_at block8_0 h1 h2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_12 : treeBlockF 12 24 node8 = true := by decide +kernel
theorem blocks8_24 : ∀ i, 0 ≤ i → i < 24 → node8 i = true := block_join blocks8_12 (fun _ h1 h2 => treeBlockF_at block8_12 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_24 : treeBlockF 24 36 node8 = true := by decide +kernel
theorem blocks8_36 : ∀ i, 0 ≤ i → i < 36 → node8 i = true := block_join blocks8_24 (fun _ h1 h2 => treeBlockF_at block8_24 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_36 : treeBlockF 36 48 node8 = true := by decide +kernel
theorem blocks8_48 : ∀ i, 0 ≤ i → i < 48 → node8 i = true := block_join blocks8_36 (fun _ h1 h2 => treeBlockF_at block8_36 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_48 : treeBlockF 48 60 node8 = true := by decide +kernel
theorem blocks8_60 : ∀ i, 0 ≤ i → i < 60 → node8 i = true := block_join blocks8_48 (fun _ h1 h2 => treeBlockF_at block8_48 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_60 : treeBlockF 60 72 node8 = true := by decide +kernel
theorem blocks8_72 : ∀ i, 0 ≤ i → i < 72 → node8 i = true := block_join blocks8_60 (fun _ h1 h2 => treeBlockF_at block8_60 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_72 : treeBlockF 72 84 node8 = true := by decide +kernel
theorem blocks8_84 : ∀ i, 0 ≤ i → i < 84 → node8 i = true := block_join blocks8_72 (fun _ h1 h2 => treeBlockF_at block8_72 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_84 : treeBlockF 84 96 node8 = true := by decide +kernel
theorem blocks8_96 : ∀ i, 0 ≤ i → i < 96 → node8 i = true := block_join blocks8_84 (fun _ h1 h2 => treeBlockF_at block8_84 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_96 : treeBlockF 96 108 node8 = true := by decide +kernel
theorem blocks8_108 : ∀ i, 0 ≤ i → i < 108 → node8 i = true := block_join blocks8_96 (fun _ h1 h2 => treeBlockF_at block8_96 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block8_108 : treeBlockF 108 111 node8 = true := by decide +kernel
theorem blocks8_111 : ∀ i, 0 ≤ i → i < 111 → node8 i = true := block_join blocks8_108 (fun _ h1 h2 => treeBlockF_at block8_108 h1 h2)
theorem lb8 : LowerBin m8 s8 g8 8 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known8 sub8 goals8 roots8 blocks8_111

def m9 : Nat := 0xffff00000000
def s9 : List Nat := [93823560581120, 56294136348672, 16557098926080, 1095216660480]
def g9 : Nat := 0x175f00000000
def bds9 : List (Nat × List Nat × Nat × Nat) := []
theorem known9 : KnownBin bds9 := by intro b hb; simp [bds9] at hb
theorem sub9 : ∀ b ∈ bds9, m9 &&& b.1 = b.1 := by intro b hb; simp [bds9] at hb
theorem goals9 : ∀ b ∈ bds9, canon b.1 g9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds9] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData9 : Nat := 0x1b6c86a33194c80f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData9 : Nat := 0xe78c70c30341
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData9 : Nat := (Nat.lor (Nat.shiftLeft 0xb2 64) 0x5935b2a73294c80f)
def forest9 : Nat → Nat × Nat := unpackForestF forestData9 3 6
def links9 : Nat → Nat → Option Nat := unpackLinksF indexData9 linkData9 6 3 6 3 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots9 : dagCheckRootsF m9 g9 bds9 (dagRefF 7 (dagTraceF m9 s9 4 forest9) links9 0) s9 4 = true := by decide +kernel
def node9 : Nat → Bool := dagCheckNodeF m9 g9 bds9 7 (dagTraceF m9 s9 4 forest9) links9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block9_0 : treeBlockF 0 7 node9 = true := by decide +kernel
theorem blocks9_7 : ∀ i, 0 ≤ i → i < 7 → node9 i = true := fun _ h1 h2 => treeBlockF_at block9_0 h1 h2
theorem lb9 : LowerBin m9 s9 g9 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known9 sub9 goals9 roots9 blocks9_7

def m10 : Nat := 0x5555555500000000
def s10 : List Nat := [1229782937960972288, 361700864106168320, 23925738092625920, 93823560581120]
def g10 : Nat := 0x1115155500000000
def bds10 : List (Nat × List Nat × Nat × Nat) := []
theorem known10 : KnownBin bds10 := by intro b hb; simp [bds10] at hb
theorem sub10 : ∀ b ∈ bds10, m10 &&& b.1 = b.1 := by intro b hb; simp [bds10] at hb
theorem goals10 : ∀ b ∈ bds10, canon b.1 g10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds10] at hb
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData10 : Nat := (Nat.lor (Nat.shiftLeft 0xc7463629d6490a6c 64) 0x43a492209086c00f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData10 : Nat := (Nat.lor (Nat.shiftLeft 0x1a2d 64) 0x58b12a44890e8701)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x19243091924209 64) 0xd24209263a88d9d) 64) 0x3a54d903a10d800f)
def forest10 : Nat → Nat × Nat := unpackForestF forestData10 3 10
def links10 : Nat → Nat → Option Nat := unpackLinksF indexData10 linkData10 7 3 10 4 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots10 : dagCheckRootsF m10 g10 bds10 (dagRefF 10 (dagTraceF m10 s10 4 forest10) links10 0) s10 4 = true := by decide +kernel
def node10 : Nat → Bool := dagCheckNodeF m10 g10 bds10 10 (dagTraceF m10 s10 4 forest10) links10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block10_0 : treeBlockF 0 10 node10 = true := by decide +kernel
theorem blocks10_10 : ∀ i, 0 ≤ i → i < 10 → node10 i = true := fun _ h1 h2 => treeBlockF_at block10_0 h1 h2
theorem lb10 : LowerBin m10 s10 g10 5 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known10 sub10 goals10 roots10 blocks10_10

def m11 : Nat := 0xffffffff00000000
def s11 : List Nat := [6148914689804861440, 3689348813882916864, 1085102592318504960, 71777214277877760, 281470681743360]
def g11 : Nat := 0x111f175f00000000
def bds11 : List (Nat × List Nat × Nat × Nat) := [(m9, s9, 5, g9), (m2, s2, 5, g2), (m6, s6, 5, g6), (m10, s10, 5, g10)]
theorem known11 : KnownBin bds11 := by
  intro b hb; simp only [bds11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact lb9
  · exact lb2
  · exact lb6
  · exact lb10
theorem sub11 : ∀ b ∈ bds11, m11 &&& b.1 = b.1 := by
  intro b hb; simp only [bds11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
theorem goals11 : ∀ b ∈ bds11, canon b.1 g11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34a4 64) 0x9d85336040d29174) 128) (Nat.lor (Nat.shiftLeft 0x945d21240b4fcad1 64) 0x72945ca1240a4fc0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9770246c04970029 64) 0x290ed45eb497ad2) 128) (Nat.lor (Nat.shiftLeft 0x52b4496d029028ee 64) 0xa45ea914aa239a85))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x36a041028de73459 64) 0xc97672499c916704) 128) (Nat.lor (Nat.shiftLeft 0x90253e345e8d14a3 64) 0x35e8c93632418c8d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x63041024ddf25e7c 64) 0x949f24a7c919f15e) 128) (Nat.lor (Nat.shiftLeft 0x7c519f029024bde0 64) 0x4860d79835260d29)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbc506e1018346604 64) 0xb9803e600c980316) 128) (Nat.lor (Nat.shiftLeft 0x24b980300249d504 64) 0x6540f9613c540d95)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x260210d145e4417 64) 0x91052440f9213c44) 128) (Nat.lor (Nat.shiftLeft 0xd91026020ece05e 64) 0x38148e04a38118e0))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x26020acd13420548 64) 0x814a20178a8442a0) 128) (Nat.lor (Nat.shiftLeft 0x9080522012880462 64) 0x98801d0208c123)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe04548114a044e81 64) 0x5e04148104a0411) 128) (Nat.lor (Nat.shiftLeft 0x8103e0a070103a04 64) 0xd810320206c001f)))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xac0ac0ac0aa2aa0a 64) 0xa09fb9f09f09f096) 64) 0x99609609609608e8) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e08e08e08e08e08 64) 0x5985085085085085) 64) 0x7c97c07c07c07c0)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7c072a7207207207 64) 0x2072072072067b67) 64) 0x670670670670670) 128) (Nat.lor (Nat.shiftLeft 0x6705cb5c05b15b05 64) 0xb05b05b059258157))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x15615605605514ab 64) 0x4a04a04a04824803) 64) 0xea3e03e03e03e03e) 128) (Nat.lor (Nat.shiftLeft 0x3d13d032b320320 64) 0x3203203202992902)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8128028028028026 64) 0x22602602602601ca) 64) 0x1c01c01c01c01c01) 128) (Nat.lor (Nat.shiftLeft 0xc01c01c01c01c01b 64) 0x11b01b00fc01e001))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xda5336 64) 0x40b09377249d691) 128) (Nat.lor (Nat.shiftLeft 0x6e241bc8e6614dd4 64) 0x5165135d21253041)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x500e71c5db0d373b 64) 0x45c6946895d76537) 64) 0x3145ca124f841c6d)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x771a5db892b12468 64) 0x64b70925c00a4a02) 64) 0x1bd17ab345ba97ae) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x252ac916112db649 64) 0x6d02926086c45eaf) 64) 0x14ab34eac8e6a94d))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c51639353c126a0 64) 0x4198d369345a2975) 64) 0xda4da09267a45869) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6012e9c12448419 64) 0x917a5c5294d7a4a4) 64) 0xd84925b245909063)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa357e4b840498c10 64) 0x6225e8694a124a82) 64) 0x91a015e7e519a936) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6a499f0290408470 64) 0x1978121c4506e101) 64) 0x88300a8f1893c624)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb9db5e74d49cb4a6 64) 0xcd19a93e6a4b9a03) 64) 0xe080e59832640c58) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30584f0d020324c 64) 0x8692a4c12970465a) 64) 0xf8f83a560d8a032)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120a95026484f144 64) 0x5e304c8612a4e179) 64) 0x30524a0f8f03a460) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd89832100a910262 64) 0x4c8592a40178f85) 64) 0x23c128e846080a8e))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2620074d1342c11 64) 0xa82432548c14a20) 64) 0x4e8b85e28148984a) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24118102a2209880 64) 0x1d0a070723e1a548) 64) 0x614a164e8505e121)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48404a0e118303e0 64) 0x80e81836040cb434) 64) 0xfc893efa43b28ee9) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa379a53e29377a4b 64) 0xd79275210d083b36) 64) 0xac78230206c001f)))))
def forest11 : Nat → Nat × Nat := unpackForestF forestData11 7 11
def links11 : Nat → Nat → Option Nat := unpackLinksF indexData11 linkData11 12 4 11 7 5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots11 : dagCheckRootsF m11 g11 bds11 (dagRefF 111 (dagTraceF m11 s11 7 forest11) links11 0) s11 7 = true := by decide +kernel
def node11 : Nat → Bool := dagCheckNodeF m11 g11 bds11 111 (dagTraceF m11 s11 7 forest11) links11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_0 : treeBlockF 0 12 node11 = true := by decide +kernel
theorem blocks11_12 : ∀ i, 0 ≤ i → i < 12 → node11 i = true := fun _ h1 h2 => treeBlockF_at block11_0 h1 h2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_12 : treeBlockF 12 24 node11 = true := by decide +kernel
theorem blocks11_24 : ∀ i, 0 ≤ i → i < 24 → node11 i = true := block_join blocks11_12 (fun _ h1 h2 => treeBlockF_at block11_12 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_24 : treeBlockF 24 36 node11 = true := by decide +kernel
theorem blocks11_36 : ∀ i, 0 ≤ i → i < 36 → node11 i = true := block_join blocks11_24 (fun _ h1 h2 => treeBlockF_at block11_24 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_36 : treeBlockF 36 48 node11 = true := by decide +kernel
theorem blocks11_48 : ∀ i, 0 ≤ i → i < 48 → node11 i = true := block_join blocks11_36 (fun _ h1 h2 => treeBlockF_at block11_36 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_48 : treeBlockF 48 60 node11 = true := by decide +kernel
theorem blocks11_60 : ∀ i, 0 ≤ i → i < 60 → node11 i = true := block_join blocks11_48 (fun _ h1 h2 => treeBlockF_at block11_48 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_60 : treeBlockF 60 72 node11 = true := by decide +kernel
theorem blocks11_72 : ∀ i, 0 ≤ i → i < 72 → node11 i = true := block_join blocks11_60 (fun _ h1 h2 => treeBlockF_at block11_60 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_72 : treeBlockF 72 84 node11 = true := by decide +kernel
theorem blocks11_84 : ∀ i, 0 ≤ i → i < 84 → node11 i = true := block_join blocks11_72 (fun _ h1 h2 => treeBlockF_at block11_72 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_84 : treeBlockF 84 96 node11 = true := by decide +kernel
theorem blocks11_96 : ∀ i, 0 ≤ i → i < 96 → node11 i = true := block_join blocks11_84 (fun _ h1 h2 => treeBlockF_at block11_84 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_96 : treeBlockF 96 108 node11 = true := by decide +kernel
theorem blocks11_108 : ∀ i, 0 ≤ i → i < 108 → node11 i = true := block_join blocks11_96 (fun _ h1 h2 => treeBlockF_at block11_96 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block11_108 : treeBlockF 108 111 node11 = true := by decide +kernel
theorem blocks11_111 : ∀ i, 0 ≤ i → i < 111 → node11 i = true := block_join blocks11_108 (fun _ h1 h2 => treeBlockF_at block11_108 h1 h2)
theorem lb11 : LowerBin m11 s11 g11 8 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known11 sub11 goals11 roots11 blocks11_111

def m12 : Nat := fullMask
def s12 : List Nat := rootStock
def g12 : Nat := 0x111f175f153fffff
def bds12 : List (Nat × List Nat × Nat × Nat) := [(m4, s4, 8, g4), (m8, s8, 8, g8), (m11, s11, 8, g11)]
theorem known12 : KnownBin bds12 := by
  intro b hb; simp only [bds12, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact lb4
  · exact lb8
  · exact lb11
theorem sub12 : ∀ b ∈ bds12, m12 &&& b.1 = b.1 := by
  intro b hb; simp only [bds12, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide
theorem goals12 : ∀ b ∈ bds12, canon b.1 g12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds12, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def forestData12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2404a920054 64) 0x8dcafc7c9b2372b7) 64) 0x1b9598dcabc6e556) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x392b91c2648dca98 64) 0x2d7e228df19b568) 64) 0xcdaac451ba306cd1)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x836588a36c44d9a2 64) 0x269d15b648ac1a44) 64) 0x44fe294991113b88) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x89cc444de2226b12 64) 0x13c88d224444cc01) 64) 0x6b708b5f845af422))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd6e1d8dd08b59844 64) 0xb7c225b6174f90b9) 64) 0x5485c9a4225ae112) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcf0a16c84d3a4225 64) 0x8e112c200b5783db) 64) 0xe3c919e0aadb0536)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe829b6c14db1e48c 64) 0xd02c6d815b740adb) 64) 0x6056d8f2465791b7) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc04d59e46dd00466 64) 0x791b6bfd1d1e469e) 64) 0xfe3647ea36bf4d95)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe469cfa4667d232b 64) 0xecd51f46dcfa36d7) 64) 0x91a6bc84fdf1498f) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x213b7909cbc84dde 64) 0x426af613c795223d) 64) 0x44d1e52c8f413479)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49a3cc4d1e5028f2 64) 0x133005a9bc4561cb) 64) 0x6dee5b6b72db3bbb) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d1dd270e5b63765 64) 0x2a3b2551d90a8e5b) 64) 0x5f75e36396d6dd48))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdcea46272dacb96d 64) 0x5dd06bce835272da) 64) 0xab9cdb1cc8c8e613) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x472da980257daa8d 64) 0xee42446aa35b8c9f) 64) 0x1aa8ced54636a937)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb82559c12aad526e 64) 0x6f8b337c595aa4da) 64) 0xd51666a8a7b731a9) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb98ccd514e6d12e3 64) 0x68591b4288da13c6) 64) 0xa8a5b5451db06d4d))))) 3008) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x83666a8a335c531a 64) 0xc4a8d613c6a8a1b5) 64) 0x44b8012b6c436f62) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b6b491f1a46a8d2 64) 0x34621b5b10d9da1) 64) 0x6d8d0474621b1b3a)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e59d262c436166e 64) 0xbe310d7d968f8cb4) 64) 0x706589c32c4d1886) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb6c8b6c645b03225 64) 0xf1912e0c435763a3) 64) 0x231cdf1886a6c415))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf620af31056d894d 64) 0xcc4159004abb0c99) 64) 0x14b8dec214452e35) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb045f14b8cec0244 64) 0x52e31afc5f14b4ce) 64) 0xbbd6d5ddaeaeed55)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x772dcbb96d5dcb62 64) 0x96999724dab916e5) 64) 0xc8b6ae45b14b4caa) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x596f5bcab2965b96 64) 0xd4cca596d52ca7ad) 64) 0x31b9698c4a594e59)))) 1472) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x92e2cc4f14b296a5 64) 0x947589b72c4d894b) 64) 0x28cb014c5612a2bc) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x511582c8ae144560 64) 0xa22b04f159288ac0) 64) 0x1452ca1aac9d14b2)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5eaa16454936aa45 64) 0x954b25ca62665313) 64) 0x2a9c5514c2dca616) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd52c9680254d178d 64) 0xea413845e35a2f19) 64) 0xd44ae8a213845e31))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa2edbd406d2a0361 64) 0x45db72771f13b6c8) 64) 0x9d9344ec1a22edad) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x336aa99b544cda6a 64) 0x664d9354a8998364) 64) 0xcc1a22eda9176ce9)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x756e4b9aca5cd451 64) 0x76cc9636c4aa3a25) 64) 0x44d1176c69236d49) 128) (Nat.lor (Nat.shiftLeft 0x1a6a4a9b12549892 64) 0x13645db123f1a11f)))))) 6080) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c88fb7c47dba22e 64) 0x5bd172d68cc7c466) 64) 0x38232db1196c88b9) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6745cb18024fd154 64) 0xc86cc6f36635a249) 64) 0xf0d98ce6cc633653)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7a1c570d94d66ca6 64) 0x7429ba214570d94c) 64) 0x66ca4f4189b20c4d) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4d949c8194640ca2 64) 0x9b2934d92de7eb6d) 64) 0x3f5b29fa5a4fd2c2))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c96e3dd3e1ee590 64) 0xf72a87b9443dc9e1) 64) 0xb25acef2aa779543) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbca29e4550ef26a7 64) 0x79343bc969b25a8d) 64) 0x92ce7456e3a1ae9d)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd54e82b27415136 64) 0x4b31cc5b0e34e871) 64) 0x95438c9e1b258cdd) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2da7016c374a29bc 64) 0x510dd25a6c962364) 64) 0xa31b4538d925c009)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3b359321ac1908b8 64) 0xde66356331aa9989) 64) 0x58cc4a866156330a) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa99c510cc0ac6605 64) 0x422e371935f0c96b) 64) 0x845c6b22e3511719)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc1adc60b6e305b6 64) 0x9825b8c12da45c66) 64) 0x2fdb617b5d0bd6b8) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x45c632ddb696ed38 64) 0xb76845b9392dc989) 64) 0x17188b18f058c702))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc6341625a0b12c84 64) 0x5b6f2bdae116daca) 64) 0x98e054c682a63015) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25f0a92e045b6729 64) 0xa3a14cd708b6c650) 64) 0x478282381411a0a0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6d05036422cb793c 64) 0x5708b2d64da5426c) 64) 0x2a1291f0948e84a4) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7025234129180946 64) 0xf84a37022cb39229) 64) 0xd0912b84596322c9))))) 3008) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf9164f88b2764624 64) 0xe22c9c8024dc892c) 64) 0x80146f21d220051a) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc852f80146720d22 64) 0x518c812c80126f) 64) 0x1fd2a0049ac7d2f8)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12671ed2a00498c 64) 0x792b8012471c9b50) 64) 0xe4d987269a3914e1) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8a68e45300248c3 64) 0x5a6a1ad330d69346) 64) 0xb29c3594d1aca600))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4914022de31b6918 64) 0xdb08c6d64632d231) 64) 0x96118cac8045b85b) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4f82d95c16c9e0b8 64) 0x5505c2682e01416c) 64) 0x960045ac552cc2a9)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e154a68aa4b8552 64) 0x5a0116a008b388d5) 64) 0xb8466da23365119b) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x89c4e0466b22335 64) 0x1118b688c594462c) 64) 0x22414c118ac88c54)))) 1472) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4022cc2216c0e93a 64) 0x845903a2c81d15c) 64) 0xfcb20745103a278) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d12c0ecb2074050 64) 0x22c61096e084b68) 64) 0x6c5b0212aa109540)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x84a70645502129a1 64) 0x716c0b8aa05c5302) 64) 0x126a109340849705) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2550292681092d08 64) 0xc360461502309811) 64) 0x83408c1604205821))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2801162008a7830 64) 0xdb81c6a80e034061) 64) 0xb5030d98186c40c1) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x36008a702c918022 64) 0x9a0a254008978245) 64) 0x100949a0496e038a)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa01c4d0092d40496 64) 0x6024b10125180928) 64) 0xa0112e00d2300691) 128) (Nat.lor (Nat.shiftLeft 0x4052680194e00ca6 64) 0x8044b4012660003f)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def indexData12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd040d040cf67 64) 0xcf41cee3cd2eccc3) 64) 0xcb0ecb00cae1ca45) 128) (Nat.lor (Nat.shiftLeft 0xc6bdc643c640c640 64) 0xc567c560c560c487)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc369c249c240c240 64) 0xc167c141c0e3bf2e) 64) 0xbec3bd0ebd00bce1) 128) (Nat.lor (Nat.shiftLeft 0xbc45b8bdb824b7a4 64) 0xb724b720b6a4b643))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb48eb461b460b460 64) 0xb387b2e5b2e0b2c1) 64) 0xb263b0aead1dad00) 128) (Nat.lor (Nat.shiftLeft 0xaca3aca0aca0aca0 64) 0xaca0ab89ab80ab80)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xab80ab80aa69a9e4 64) 0xa9e0a8c9a8c0a844) 128) (Nat.lor (Nat.shiftLeft 0xa821a7a4a7a0a781 64) 0xa780a669a641a640)))) 1152) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa640a621a620a5a4 64) 0xa505a4e1a483a2ce) 64) 0xa263a0aea0a0a024) 128) (Nat.lor (Nat.shiftLeft 0xa0209fe29fe09fa2 64) 0x9fa09f629e689add)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9ac099c899a19962 64) 0x9960996098499840) 128) (Nat.lor (Nat.shiftLeft 0x9840984097679741 64) 0x96e396e096c1950e))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94a394a094a092ee 64) 0x92e092c192a19205) 64) 0x8e7d8e418e408d48) 128) (Nat.lor (Nat.shiftLeft 0x8d408c488c218bc3 64) 0x8bc08bc08ae78ae0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8ae08a0788e98883 64) 0x8880888086ce86a1) 128) (Nat.lor (Nat.shiftLeft 0x86a086a086a085c7 64) 0x85638560856083ae))))) 2304) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x83a08381838082e5 64) 0x81c97e3d7dc37c0e) 64) 0x7be17be07be07b07) 128) (Nat.lor (Nat.shiftLeft 0x7a657a607a4179e3 64) 0x79e079e0782e7820)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77e277e077e077e0 64) 0x77e076e876e076e0) 128) (Nat.lor (Nat.shiftLeft 0x76e076e075aa75a0 64) 0x75a0756274e47464))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x73e473e073646fdd 64) 0x6fc06ea96ea06e81) 64) 0x6e806e426e406d48) 128) (Nat.lor (Nat.shiftLeft 0x6d406ce36ce06ce0 64) 0x6ce06ce06ce06ce0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6bc96bc06bc06bc0 64) 0x6bc06aa96a246a20) 128) (Nat.lor (Nat.shiftLeft 0x6909690068846823 64) 0x68206820666e6641)))) 1152) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6621658565236501 64) 0x6500634e634062c4) 64) 0x62c0628262806242) 128) (Nat.lor (Nat.shiftLeft 0x6240624062026108 64) 0x60e1606460606041)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60405f295f015f00 64) 0x5f005ee15ee05e64) 128) (Nat.lor (Nat.shiftLeft 0x5add5aa15aa059a8 64) 0x5962596059605849))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x57e357e057c1560e 64) 0x55e155e055e055e0) 64) 0x550754e154e054e0) 128) (Nat.lor (Nat.shiftLeft 0x54e054e054c154c0 64) 0x538a532353205320)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5320516e51605141 64) 0x5121508550615041) 128) (Nat.lor (Nat.shiftLeft 0x5040504050024f46 64) 0x4f404f404f404f40)))))) 4608) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e484e214e204e20 64) 0x4e204e204d284d01) 64) 0x497d496048684841) 128) (Nat.lor (Nat.shiftLeft 0x4840474847214701 64) 0x4700460845c245c0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x45c044a944434440 64) 0x4440436743604360) 128) (Nat.lor (Nat.shiftLeft 0x4287422342204220 64) 0x42204201404e4021))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4020402040204020 64) 0x3f473f213f203f20) 64) 0x3f203f013f003f00) 128) (Nat.lor (Nat.shiftLeft 0x3dca3d633d603d60 64) 0x3d603d603d603bae)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ba03b813b613b60 64) 0x3ac53aa13aa03a62) 128) (Nat.lor (Nat.shiftLeft 0x3a603a4139863869 64) 0x3860374933bd33a0)))) 1152) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x33a032c732c032c0 64) 0x32a132a032a032a0) 64) 0x32a032813280314a) 128) (Nat.lor (Nat.shiftLeft 0x3121312030c32f0e 64) 0x2e652e602e602e60)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e602e602da62da0 64) 0x2d812d802d232d20) 128) (Nat.lor (Nat.shiftLeft 0x2d202d202d202d20 64) 0x2b6e2b602b602b60))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2b602b602a682a60 64) 0x2a222a202a202a20) 64) 0x2a202a2028ea28e0) 128) (Nat.lor (Nat.shiftLeft 0x28e028a228a028a0 64) 0x28a028a028a027a8)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x27a0276227602760 64) 0x2722272027202720) 128) (Nat.lor (Nat.shiftLeft 0x27202720272025ea 64) 0x25e025e025a22524))))) 2304) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24a42424242023a4 64) 0x201d20001fe11fe0) 64) 0x1ec91ec01e821e80) 128) (Nat.lor (Nat.shiftLeft 0x1d881d801d611d60 64) 0x1c491c401c021c00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b081b001aa31aa0 64) 0x1aa01aa01aa01aa0) 128) (Nat.lor (Nat.shiftLeft 0x1aa0198919801980 64) 0x1980198019801980))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1869180318001800 64) 0x1800180018001800) 64) 0x164e1621160115e1) 128) (Nat.lor (Nat.shiftLeft 0x15e015e015e01583 64) 0x14e514e014e014c1)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14c014a113e61383 64) 0x1342134013401340) 128) (Nat.lor (Nat.shiftLeft 0x1340132113201320 64) 0x1320132013201301)))) 1152) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1300114e114010c4 64) 0x10c0108210801080) 64) 0x1042104010401040) 128) (Nat.lor (Nat.shiftLeft 0x10020f080f000ea3 64) 0xea00e050e000e00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe000da30da00da0 64) 0xda00d050d000d00) 128) (Nat.lor (Nat.shiftLeft 0xd000d000ca30ca0 64) 0xca00ca00ca00ca0))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc050c000a8c0a04 64) 0xa000a000a0009c2) 64) 0x9c009c009c008a9) 128) (Nat.lor (Nat.shiftLeft 0x8a0082408010784 64) 0x780076107600760)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x760072207200720 64) 0x7200720060905e1) 128) (Nat.lor (Nat.shiftLeft 0x5e005e005c105c0 64) 0x54401bd002c0001)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def linkData12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb4af805d6c 64) 0x745aa4829523e2d0) 64) 0x681649002a472552) 128) (Nat.lor (Nat.shiftLeft 0x3e4d86ea6033cb23 64) 0xc49b9664c471a4a2)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc9230705b8b82d42 64) 0x516616cb11b45380) 128) (Nat.lor (Nat.shiftLeft 0xd29459946674a101 64) 0x64b8dd25a31d6c34))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xae47054019adc5c 64) 0x56a12ab303d588c3) 64) 0x6ba6d359265aab3a) 128) (Nat.lor (Nat.shiftLeft 0xd45da2dcc3162340 64) 0xaf13457515274589)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x368e4ae1ba9a2384 64) 0xc88017c268b62c65) 128) (Nat.lor (Nat.shiftLeft 0x1203adf16d6e7feb 64) 0x6c6adae326d517b6)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9881b3c3ed9a036c 64) 0x6ffb61881abc3ed5) 64) 0xa2e6aaf096f724b5) 128) (Nat.lor (Nat.shiftLeft 0xb3459d852c71f95f 64) 0x32caec7a56e3c2b3)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d9578e8aac6e54c 64) 0xdc2a2a493f4509d9) 128) (Nat.lor (Nat.shiftLeft 0x604dc882670ec747 64) 0xd23841ed920dadcf))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56d809b343ad963 64) 0x46ad19b55829aa43) 128) (Nat.lor (Nat.shiftLeft 0xb199fa8cb18b668c 64) 0x1b2c0ad920869cfa)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34d809b70a2db602 64) 0x6bcfc3527f9a8982) 128) (Nat.lor (Nat.shiftLeft 0x5b40d2d24c965124 64) 0xb0c111b5f88ccff4))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x65145b7410db4192 64) 0x7a159392609a8b64) 64) 0xc52f6e916364661a) 128) (Nat.lor (Nat.shiftLeft 0xe078d32292909b14 64) 0x48ac1a4484d22949)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x82aa40288a23589a 64) 0x9974cca424e17d21) 128) (Nat.lor (Nat.shiftLeft 0x965b80d2d406166 64) 0x2dcb10665399e294))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x514616ca10784b8 64) 0x5525a2b34c4d89e4) 128) (Nat.lor (Nat.shiftLeft 0x464c04b6dc5eb6a2 64) 0x65b316ed881969cc)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf34a029a30ccd09c 64) 0x82d4cb1664f0a710) 128) (Nat.lor (Nat.shiftLeft 0xe5093627c0d93d89 64) 0x9e0aa9222348826)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9746e8ae03653235 64) 0x8df1946e8be36c3d) 64) 0x19e1c8cafec637ce) 128) (Nat.lor (Nat.shiftLeft 0x3143cd9e2e6cd0e3 64) 0x657f5a7c5ad39f36)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9af016f71cb5b2a5 64) 0x9d832c6a394f44ca) 128) (Nat.lor (Nat.shiftLeft 0x595c51c862871513 64) 0xf4c89ec504ee2727))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3131378949ac444c 64) 0xc54262fde7c7fab6) 128) (Nat.lor (Nat.shiftLeft 0x43ada2006c10ed6e 64) 0x7d6b6bf117a008ba)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfac7c876363ef181 64) 0xf86990ec6e7ee36b) 128) (Nat.lor (Nat.shiftLeft 0xfcd39f769a24e7c8 64) 0x64bc1845d01bada5)))))) 4352) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbd6906ab28975849 64) 0xa6daceb6934db29b) 64) 0x4d84c22cc4c96571) 128) (Nat.lor (Nat.shiftLeft 0x8ad3245591227455 64) 0x136850b24329f0ef)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4e04c9743a8b2430 64) 0x551b02890b934037) 128) (Nat.lor (Nat.shiftLeft 0x3e1595f1946f8611 64) 0x6c84cb04285b0ef4))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf109a74304be3689 64) 0xa9914cc7ba4a2a52) 128) (Nat.lor (Nat.shiftLeft 0x30965b83c2d42c96 64) 0x62dcb11b45380b29)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x456946674a101a4b 64) 0x8ef25b0f56f872b7) 128) (Nat.lor (Nat.shiftLeft 0x3f35b6206df0fb6e 64) 0x805b6c40d7e1f6bd)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf35b871acc1cd4e 64) 0x96a50235186cb7c) 64) 0x345b6162d6771698) 128) (Nat.lor (Nat.shiftLeft 0x54b3980596122c70 64) 0x896177cafb8a56d9)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2aec09535189fa2 64) 0x24eca826e4213380) 128) (Nat.lor (Nat.shiftLeft 0x2363ef1a20f6f8fb 64) 0xd6e836b6c18dba0b))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6db0536c809af400 64) 0xd75de2bac7955802) 128) (Nat.lor (Nat.shiftLeft 0x374111b6076dd033 64) 0x6d815b63f4d39f76)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9aa294d29ca2be91 64) 0xe2008e8fc4647d5a) 128) (Nat.lor (Nat.shiftLeft 0x63eada9fb6d30136 64) 0x6809ab0a0d549a2b))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa3195933caa81654 64) 0x6008ccff4657eda7) 64) 0x3e8d35fc6d8fa57c) 128) (Nat.lor (Nat.shiftLeft 0x7deba3fd1d1fb6f8 64) 0xfe3647d6373f71b5)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfa8ca283667e9b28 64) 0x364f456272511350) 128) (Nat.lor (Nat.shiftLeft 0xf098becdb1f66a8f 64) 0xc4667de32beadb9f))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x46daa037c751ae0b 64) 0x6d31f1290921447b) 128) (Nat.lor (Nat.shiftLeft 0x9a3e2930284804c 64) 0x144775372b498944)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49c1ea42040b7170 64) 0x5a84a2cc05962160) 128) (Nat.lor (Nat.shiftLeft 0xa733c5280a28c1e1 64) 0x4216c970504b42b6)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x989213c7ac98134d 64) 0xb8b86d425366325b) 64) 0x1036d399e6940534) 128) (Nat.lor (Nat.shiftLeft 0x613da13985b9802c 64) 0x49514e20ca12484f)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81927af51547b09e 64) 0x3d0491e602815138) 128) (Nat.lor (Nat.shiftLeft 0x7a89a0524e1e8268 64) 0x119387989a050921))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeb4883397c7a4b22 64) 0xd257019298f39347) 128) (Nat.lor (Nat.shiftLeft 0x940a4071bdff8daf 64) 0xec6b7ce3541d19e0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x98cd0246580db7c0 64) 0x2db9ff6dafeb4f7e) 128) (Nat.lor (Nat.shiftLeft 0x5a73e6d35dc2dee2 64) 0x16b634b3afe58d43))))))) 8768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x29e8814b294a3904 64) 0x50df227e9193d7c0) 64) 0x9dbde4e5ee26ef69) 128) (Nat.lor (Nat.shiftLeft 0x35790998404c419a 64) 0xd805d680e2b21355)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81d56d0e8b64788a 64) 0xc3b4551826c8c257) 128) (Nat.lor (Nat.shiftLeft 0xc779b03bd1d1d48d 64) 0xe8464269b60b6da))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x106c80cb607749c 64) 0x3984d0a3af80cd6c) 64) 0x75db41a8d91db4a8) 128) (Nat.lor (Nat.shiftLeft 0xed1547642a39cd51 64) 0xd78d893c6034db22)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a4d1d58dcea4620 64) 0xe1b7174da8506cc2) 128) (Nat.lor (Nat.shiftLeft 0xdb62065a724ed352 64) 0x229a5094506c9eb3)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc4e4a226ace93119 64) 0xabe1a8d71cd6a05d) 64) 0x56d02eb48a159410) 128) (Nat.lor (Nat.shiftLeft 0xac26a36e269b6ba2 64) 0xd79d06a46096d678)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb49325959d2c2909 64) 0x3d2809ab9cdb1256) 128) (Nat.lor (Nat.shiftLeft 0xb093c6873632240d 64) 0xf09a6d8e61345c2b))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7b555b96cadaf0b6 64) 0xf781b5bbed9ddc6c) 128) (Nat.lor (Nat.shiftLeft 0x6ec35f32daebacd6 64) 0xdd36b2e935773daa)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb96d4d236a2e196b 64) 0x700b537a5a58c2ce) 128) (Nat.lor (Nat.shiftLeft 0xc59665c0b1ad8585 64) 0x8c2aec59566f0aaa))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c4fd0f2764f9372 64) 0x99b1c591ac490e) 64) 0x42446e8ae3625501) 128) (Nat.lor (Nat.shiftLeft 0xb298069482f4a207 64) 0x8501c64f8da27006)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8be01a5e0992e81e 64) 0x1706e4a63605119b) 128) (Nat.lor (Nat.shiftLeft 0x288c4a74531382fc 64) 0x5917cadca656d5bc))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb3312595c22ace09 64) 0x555dcaa312999524) 128) (Nat.lor (Nat.shiftLeft 0xcadf9666f8b2ae45 64) 0x917525ca612d30db)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6836da4996ca27b6 64) 0x15bcb70965b56f2b) 128) (Nat.lor (Nat.shiftLeft 0xca8152558a8b6e56 64) 0x572a0599446ea35)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x373198516dc0db6a 64) 0x69b3172d883c69c) 64) 0x2bb4d438a48c0504) 128) (Nat.lor (Nat.shiftLeft 0xda27a159390289a8 64) 0xb64c5ae288dba5c3)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcd2a1d25d1b62c8d 64) 0xa9446d09e0784b05) 128) (Nat.lor (Nat.shiftLeft 0x82b8799486b4a00a 64) 0x31b8bd8d44cc662e))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x631362da9b06cc79 64) 0xb4e035a69b45340b) 128) (Nat.lor (Nat.shiftLeft 0x2920514518ca09f2 64) 0x4e47f262d714c15d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e35a950472e8d61 64) 0x3c034962ea9b5504) 128) (Nat.lor (Nat.shiftLeft 0xccab26512cb72ea5 64) 0xb43329c0594a2b4a)))))) 4352) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30b6509c98dee3c6 64) 0xb71633b8918dc34d) 64) 0xee026e6f536b1499) 128) (Nat.lor (Nat.shiftLeft 0xd884caaaa6352d31 64) 0x23a93d0d4964ea47)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f921b1459dbc2cc 64) 0xc41656eca7b70539) 128) (Nat.lor (Nat.shiftLeft 0xb32967714a6c8a3b 64) 0x5e519ab2862a1425))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5497b544b94b25a2 64) 0x7d7c699bc188dd0b) 128) (Nat.lor (Nat.shiftLeft 0x9adc06d6a032b30a 64) 0x3589996d4ca36631)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ab132d549a2bace 64) 0x95933caab3c5451c) 128) (Nat.lor (Nat.shiftLeft 0x27a4a935685aa34d 64) 0x1f1378e04cb74465)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb234ad5196268d20 64) 0x3406f3e12f5f0c46) 64) 0xd8d0360648be342d) 128) (Nat.lor (Nat.shiftLeft 0xb1378f0d047430db 64) 0xe3311a9938cc28b6)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0f1b50b2d98b96c 64) 0x40db4e4dda6a3653) 128) (Nat.lor (Nat.shiftLeft 0x49428a0c93d6789c 64) 0x9304d59d262cdd7c))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5ecb03331f1988e0 64) 0x637c06dbc132dd0) 128) (Nat.lor (Nat.shiftLeft 0x3c6e0cb9386589a0 64) 0x379f00dcf04ce741)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6738328db1936c0c 64) 0x7b50648be3225c17) 128) (Nat.lor (Nat.shiftLeft 0xa2a0c7c64639be2a 64) 0x79f156ad8c49685b))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b03135b94dadaa8 64) 0x45e5b62ea9a9f189) 64) 0x4d8a7a6054096312) 128) (Nat.lor (Nat.shiftLeft 0x9b9534daab12e53c 64) 0x96b155bd88adca8d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6d6a1b7b4edb5a36 64) 0xd699369689b3980d) 128) (Nat.lor (Nat.shiftLeft 0x959f6c6ce361669a 64) 0xfb2ad6d906aec6b5))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3630b7b165b96e2d 64) 0xac615f62caf31456) 128) (Nat.lor (Nat.shiftLeft 0xd882b2be9535d8a9 64) 0x2e25451827e8613b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24c9b8f84cd7b4e8 64) 0xb3268619321345b0) 128) (Nat.lor (Nat.shiftLeft 0x5b2d00f16402cb02 64) 0xd453163288c21445)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe9323045f15a490c 64) 0x2445a4ae2c45501) 64) 0x929805948324a20b) 128) (Nat.lor (Nat.shiftLeft 0x65016d4d8a7a685f 64) 0x8be29f5b97cadabd)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb5d5e9aaaf25b978 64) 0x2dabb96c5bcaf2da) 128) (Nat.lor (Nat.shiftLeft 0x5756d4dcbaa6d42d 64) 0x25124919742dcb99))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6d5c8b62a44b94f2 64) 0x5aa62785b53a2a09) 128) (Nat.lor (Nat.shiftLeft 0x914d2584d35d199a 64) 0xc9a6d54196a2a696)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa54cb4ade5996f2a 64) 0xc251555b5332ac99) 128) (Nat.lor (Nat.shiftLeft 0x55325ca612d59cac 64) 0x62540ad288b546e)))))))) 17472) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5a63103cdb8ba6d4 64) 0x28366065b10b6d38) 64) 0x3169a85149100a09) 128) (Nat.lor (Nat.shiftLeft 0xb44f456272051350 64) 0xf098ac0510de288b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3a5c37d2a1fa5f16 64) 0x62782d92c0ccae1b) 128) (Nat.lor (Nat.shiftLeft 0xe5215f2806f15826 64) 0xa371751a8508cc64))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc6258db72c4d88df 64) 0x69c05b4d368a681a) 64) 0x5240a28a24941390) 128) (Nat.lor (Nat.shiftLeft 0x9c8f64c55e2a8b01 64) 0x4c5709a2b2050322)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x98af1440b8a62b85 64) 0x1025298ac9440c52) 128) (Nat.lor (Nat.shiftLeft 0xe2be950642f8ae96 64) 0x456ca22b44f00b25)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8ac014550b6298df 64) 0x14f6e8ab27454cbe) 64) 0x2a85914d4dca9a6d) 128) (Nat.lor (Nat.shiftLeft 0x54932894599522ca 64) 0x2c14e034a5166518)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c284a716c538aa2 64) 0xa09994f4caa696e5) 128) (Nat.lor (Nat.shiftLeft 0x30b6b0b1bd838d6c 64) 0xc675fe31ae09bd6))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc4daaaa6b52d352f 64) 0xa99d764ccb8a6545) 128) (Nat.lor (Nat.shiftLeft 0xd27a1292c9048e3d 64) 0x2435c0b7adc5b96c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2dab594f5a0a72ca 64) 0x52cdc294b2147584) 128) (Nat.lor (Nat.shiftLeft 0xa32ae50c20284aa9 64) 0x2f544972964b4856))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8a0c7c4be3a032d 64) 0x303c69019b4406da) 64) 0x2904e13c268a2c6) 128) (Nat.lor (Nat.shiftLeft 0x225be28b5d1408f 64) 0x89747406da60b6d2)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x586880cb405109c 64) 0x2544d13e6f094370) 128) (Nat.lor (Nat.shiftLeft 0x69b224c4d019adc 64) 0x9456d505b4a80d84))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x516ba19b59141aa8 64) 0xb6d45202da8d1652) 128) (Nat.lor (Nat.shiftLeft 0x68ae970564cf2aa5 64) 0xb9514b1b227d1f13)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e89eb6446dae03 64) 0x2d313c2689d8344d) 128) (Nat.lor (Nat.shiftLeft 0x41a26a9501a6cc98 64) 0x3654e5aaa70d504f)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69c9bb4d4d89b144 64) 0x4d53406c99834079) 64) 0xbe260da12b6c0985) 128) (Nat.lor (Nat.shiftLeft 0x6e06eb68a2db43c6 64) 0xd228365161b0a5ed)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x652e6a26096d2e0b 64) 0x4932594b72c28f95) 128) (Nat.lor (Nat.shiftLeft 0xd464aaa58db1266d 64) 0x89447c4ae3a244d7))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b698951344989a 64) 0x24a4d1264d892a4c) 128) (Nat.lor (Nat.shiftLeft 0x79b7250db46669c 64) 0x93b4d4909b1304d5)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x228d090c64481be2 64) 0x3edd09a6d80db683) 128) (Nat.lor (Nat.shiftLeft 0x5b2032d80912888 64) 0xe47c46e3819edf01)))))) 4352) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb6f04cb74065b823 64) 0x4db1196c84f14452) 64) 0x637a8f1ad468cea1) 128) (Nat.lor (Nat.shiftLeft 0xc63509b7a7edb93a 64) 0x6d69936a4c5b3a5a)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd99296c691b6207d 64) 0xa79b2d381569a8f1) 128) (Nat.lor (Nat.shiftLeft 0x6f474b5a3059d172 64) 0xc68414b414a52045))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x248f28e4714607ca 64) 0x182a5048f26e4713) 128) (Nat.lor (Nat.shiftLeft 0x636c9a9c69a1154c 64) 0x88017c3acba1345b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd2d06196402cb0 64) 0x14c511124f87ba70) 128) (Nat.lor (Nat.shiftLeft 0x34cbe01a5e0992e8 64) 0x59703fcb61d4590)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaf2883e9643f93e1 64) 0xd29d10e2b87c9540) 64) 0x2c960784a02b2480) 128) (Nat.lor (Nat.shiftLeft 0x692042d301025f10 64) 0xb6e87ea7c3a13a21)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4570e42a80692c16 64) 0xc940ac4900b24046) 128) (Nat.lor (Nat.shiftLeft 0x25400d280f251075 64) 0x69c01b4d060a3118))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5150726c831351c8 64) 0x9a1189180948a821) 128) (Nat.lor (Nat.shiftLeft 0x4640ca28d65106e2 64) 0x5c0192d3ecbc1c25)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c2c87014402eb 64) 0x71c35b5006da7fb6) 128) (Nat.lor (Nat.shiftLeft 0x5269ae974d64d36a 64) 0xa5cb513f8b49fa58))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44b2ba15959128aa 64) 0x8b6544e62c87da7c) 64) 0x3b13a1f4590f92a8) 128) (Nat.lor (Nat.shiftLeft 0x7c1443dc9e0164b0 64) 0xf226879154030b31)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd8594f52aa7a1542 64) 0xcca31e6514f126a7) 128) (Nat.lor (Nat.shiftLeft 0x8134124971de4b41 64) 0x2f876168394b01d))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x95b80dada61b6d2e 64) 0x9b4932d94b96c275) 128) (Nat.lor (Nat.shiftLeft 0xb5d3a9aa8965b43c 64) 0x2d225165158b09d2)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x564e82a27316c380 64) 0xb61c29f0e54e8721) 128) (Nat.lor (Nat.shiftLeft 0x5438c9e01a4b0e02 64) 0x887016c378961bc5)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10102dc7096d2b4a 64) 0x31be5146325c6e92) 64) 0xd26a3717b1a8998c) 128) (Nat.lor (Nat.shiftLeft 0xc64c62060a71b453 64) 0x41827c0393205098)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8dc9340748c0a245 64) 0xe0b70785a8592cc) 128) (Nat.lor (Nat.shiftLeft 0x2d962368a70dc535 64) 0x148de89c6b44633a))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2118d0f4de86a6b4 64) 0x3133a1298d0849e8) 128) (Nat.lor (Nat.shiftLeft 0x2a4e4092691a91c8 64) 0xb48a09a430092120)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25bcfc2dc7b16b3b 64) 0x8b51da59ce72cc71) 128) (Nat.lor (Nat.shiftLeft 0x163370b111a51cdb 64) 0x28c4594504c979b2))))))) 8704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b80225a654782ee 64) 0x38133190a06c86ba) 64) 0x642c4b21ac190ce0) 128) (Nat.lor (Nat.shiftLeft 0x8867144326b71775 64) 0xb4d46ac69b553492)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb1a2950d02ac6795 64) 0x53342b198150bf6c) 128) (Nat.lor (Nat.shiftLeft 0x86557c316ba192d7 64) 0xb58da56465265b3))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18ad94b969c06b4a 64) 0x2cda3174d08a42da) 128) (Nat.lor (Nat.shiftLeft 0x4b96506c9e96e4e4 64) 0xa226a5c13126a3e1)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8b1a0be8c04ab7c2 64) 0xa8be18b5b8bdada6) 128) (Nat.lor (Nat.shiftLeft 0x236e30db69845b8c 64) 0x12da5fb6c2eebe17)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd5d0bd6b85a46d2a 64) 0xe32934db8bb6da5d) 64) 0x34e02da515ad18b9) 128) (Nat.lor (Nat.shiftLeft 0x6845196d258b2832 64) 0x4f4b82724c1352dc)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9896b1e0b48e04d4 64) 0x6c2ce341331900b8) 128) (Nat.lor (Nat.shiftLeft 0xc0591682c4b215ed 64) 0x70772804d47c0363))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc1331d0ad8e05646 64) 0x82ae3014ed80aa2f) 128) (Nat.lor (Nat.shiftLeft 0x8549701d89814f1d 64) 0xa66b85247828e38)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1351b0a28d04cc64 64) 0x6630142da0a06c8) 128) (Nat.lor (Nat.shiftLeft 0x38240278ae138950 64) 0x9b0a84d47c06e3c1))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x331d0988e04bc682 64) 0x5a3012adf0946e04) 64) 0x91601bc981249d09) 128) (Nat.lor (Nat.shiftLeft 0x12b808c5c051a611 64) 0x8520162804634e01)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a680e8f81647a02 64) 0x25c2312600c90007) 128) (Nat.lor (Nat.shiftLeft 0x2584624e04526828 64) 0x4b80625a6ac6f32e))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x371911acc78d4634 64) 0x673023317918cb68) 128) (Nat.lor (Nat.shiftLeft 0xc45836f2b9b5950d 64) 0x9ca56c646b4f22da)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7010d349f2de4e96 64) 0xb24cb392058c8f29) 128) (Nat.lor (Nat.shiftLeft 0xe4714e05ca691e4f 64) 0xc8e27c4693b22c9c)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8f04cc7126435131 64) 0x224b20ee9505f490) 64) 0x43a441a0be09a5d0) 128) (Nat.lor (Nat.shiftLeft 0x1b2982d948198a20 64) 0x78500764884297c0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf524106910672f82 64) 0x6174064a60785204) 128) (Nat.lor (Nat.shiftLeft 0xf2882d940204b20e 64) 0xd50604b83fa5419))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4be08e5d00d2582d 64) 0x92818c920784806f) 128) (Nat.lor (Nat.shiftLeft 0x4883e97c1012e0f6 64) 0x950642f82317402c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x960784a0492482d9 64) 0x200592600c920792) 128) (Nat.lor (Nat.shiftLeft 0xb83bb6a1d9b300cd 64) 0x387569a3a14e1cca)))))) 4352) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x68e45301827c0b13 64) 0xd1c1350de9981649) 64) 0xc3724d1b4a70d853) 128) (Nat.lor (Nat.shiftLeft 0x46b2980492e01896 64) 0x8c25e0372e02c964)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x16eb706f5b4686d2 64) 0x33b61145ae8ccd64) 128) (Nat.lor (Nat.shiftLeft 0x506aa0cb51194b48 64) 0xc85844b2ba319591))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28aa816544442c82 64) 0x4164138b20bc5505) 128) (Nat.lor (Nat.shiftLeft 0xd2682e0141853e0a 64) 0x49d0602b82f93c16)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc960905904e2c82c 64) 0x966148b28b053857) 128) (Nat.lor (Nat.shiftLeft 0x29a2b12e15496870 64) 0x5f0522d021960120)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa609c4b04e270241 64) 0x4c14ab70795b4516) 64) 0xda0db69141b289ed) 128) (Nat.lor (Nat.shiftLeft 0x844d6b22635112cb 64) 0x681a5a44a2ca2496)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111cac88c544442d 64) 0x8211540fc9a07605) 128) (Nat.lor (Nat.shiftLeft 0x362d8211640c0b6 64) 0x7e590272d81d964))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdd3e0869d0412c8 64) 0x2015c0f8a207a4f0) 128) (Nat.lor (Nat.shiftLeft 0x3c2581d0140d8aa0 64) 0x604d0270281b16c0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8a605e4d02a2581 64) 0x30140c8aa05c4d02) 128) (Nat.lor (Nat.shiftLeft 0x50281816c0bcaa05 64) 0xc53029258120140a))))) 2176) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8aa0524d02302813 64) 0x86c0982a04a13024) 64) 0x681182c0e0b706e) 128) (Nat.lor (Nat.shiftLeft 0x5b4352aa1a1540cc 64) 0xa70625342d26a161)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x340ac970504b4220 64) 0x2c1081400d2c02c9) 128) (Nat.lor (Nat.shiftLeft 0x50074880212c075a 64) 0xa0380d01e6dc0db6))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa069b3032d880429 64) 0x408949060a30304d) 128) (Nat.lor (Nat.shiftLeft 0x80a26a0b24605122 64) 0x8224b80325a0914c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdae00cd50144a8 64) 0x895c048a201e550) 128) (Nat.lor (Nat.shiftLeft 0xe2680224e045268 64) 0x12914102dc0696a0)))) 1088) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30b30165880a28c0 64) 0x4945014a600a4d00) 64) 0x748c03245010a700) 128) (Nat.lor (Nat.shiftLeft 0x6534888de4346b21 64) 0x23390518c804de3f)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x26b1f1338f498c1f 64) 0x49e0aa4d04d25804) 128) (Nat.lor (Nat.shiftLeft 0x9287848e38a461a9 64) 0x228d25bc622dc2d1))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b150b50a659c452 64) 0xcc1c963080b103e5) 128) (Nat.lor (Nat.shiftLeft 0x3c1729c0a94d04c9 64) 0x78104b80225b1b35)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf885adc20d5de36a 64) 0x6e515f6a4adb0e55) 128) (Nat.lor (Nat.shiftLeft 0xd4a2a68b13f3609d 64) 0x9144dc012660003f)))))))))
def forest12 : Nat → Nat × Nat := unpackForestF forestData12 10 11
def links12 : Nat → Nat → Option Nat := unpackLinksF indexData12 linkData12 16 5 11 10 6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem roots12 : dagCheckRootsF m12 g12 bds12 (dagRefF 578 (dagTraceF m12 s12 9 forest12) links12 0) s12 9 = true := by decide +kernel
def node12 : Nat → Bool := dagCheckNodeF m12 g12 bds12 578 (dagTraceF m12 s12 9 forest12) links12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_0 : treeBlockF 0 12 node12 = true := by decide +kernel
theorem blocks12_12 : ∀ i, 0 ≤ i → i < 12 → node12 i = true := fun _ h1 h2 => treeBlockF_at block12_0 h1 h2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_12 : treeBlockF 12 24 node12 = true := by decide +kernel
theorem blocks12_24 : ∀ i, 0 ≤ i → i < 24 → node12 i = true := block_join blocks12_12 (fun _ h1 h2 => treeBlockF_at block12_12 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_24 : treeBlockF 24 36 node12 = true := by decide +kernel
theorem blocks12_36 : ∀ i, 0 ≤ i → i < 36 → node12 i = true := block_join blocks12_24 (fun _ h1 h2 => treeBlockF_at block12_24 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_36 : treeBlockF 36 48 node12 = true := by decide +kernel
theorem blocks12_48 : ∀ i, 0 ≤ i → i < 48 → node12 i = true := block_join blocks12_36 (fun _ h1 h2 => treeBlockF_at block12_36 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_48 : treeBlockF 48 60 node12 = true := by decide +kernel
theorem blocks12_60 : ∀ i, 0 ≤ i → i < 60 → node12 i = true := block_join blocks12_48 (fun _ h1 h2 => treeBlockF_at block12_48 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_60 : treeBlockF 60 72 node12 = true := by decide +kernel
theorem blocks12_72 : ∀ i, 0 ≤ i → i < 72 → node12 i = true := block_join blocks12_60 (fun _ h1 h2 => treeBlockF_at block12_60 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_72 : treeBlockF 72 84 node12 = true := by decide +kernel
theorem blocks12_84 : ∀ i, 0 ≤ i → i < 84 → node12 i = true := block_join blocks12_72 (fun _ h1 h2 => treeBlockF_at block12_72 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_84 : treeBlockF 84 96 node12 = true := by decide +kernel
theorem blocks12_96 : ∀ i, 0 ≤ i → i < 96 → node12 i = true := block_join blocks12_84 (fun _ h1 h2 => treeBlockF_at block12_84 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_96 : treeBlockF 96 108 node12 = true := by decide +kernel
theorem blocks12_108 : ∀ i, 0 ≤ i → i < 108 → node12 i = true := block_join blocks12_96 (fun _ h1 h2 => treeBlockF_at block12_96 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_108 : treeBlockF 108 120 node12 = true := by decide +kernel
theorem blocks12_120 : ∀ i, 0 ≤ i → i < 120 → node12 i = true := block_join blocks12_108 (fun _ h1 h2 => treeBlockF_at block12_108 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_120 : treeBlockF 120 132 node12 = true := by decide +kernel
theorem blocks12_132 : ∀ i, 0 ≤ i → i < 132 → node12 i = true := block_join blocks12_120 (fun _ h1 h2 => treeBlockF_at block12_120 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_132 : treeBlockF 132 144 node12 = true := by decide +kernel
theorem blocks12_144 : ∀ i, 0 ≤ i → i < 144 → node12 i = true := block_join blocks12_132 (fun _ h1 h2 => treeBlockF_at block12_132 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_144 : treeBlockF 144 156 node12 = true := by decide +kernel
theorem blocks12_156 : ∀ i, 0 ≤ i → i < 156 → node12 i = true := block_join blocks12_144 (fun _ h1 h2 => treeBlockF_at block12_144 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_156 : treeBlockF 156 168 node12 = true := by decide +kernel
theorem blocks12_168 : ∀ i, 0 ≤ i → i < 168 → node12 i = true := block_join blocks12_156 (fun _ h1 h2 => treeBlockF_at block12_156 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_168 : treeBlockF 168 180 node12 = true := by decide +kernel
theorem blocks12_180 : ∀ i, 0 ≤ i → i < 180 → node12 i = true := block_join blocks12_168 (fun _ h1 h2 => treeBlockF_at block12_168 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_180 : treeBlockF 180 192 node12 = true := by decide +kernel
theorem blocks12_192 : ∀ i, 0 ≤ i → i < 192 → node12 i = true := block_join blocks12_180 (fun _ h1 h2 => treeBlockF_at block12_180 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_192 : treeBlockF 192 204 node12 = true := by decide +kernel
theorem blocks12_204 : ∀ i, 0 ≤ i → i < 204 → node12 i = true := block_join blocks12_192 (fun _ h1 h2 => treeBlockF_at block12_192 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_204 : treeBlockF 204 216 node12 = true := by decide +kernel
theorem blocks12_216 : ∀ i, 0 ≤ i → i < 216 → node12 i = true := block_join blocks12_204 (fun _ h1 h2 => treeBlockF_at block12_204 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_216 : treeBlockF 216 228 node12 = true := by decide +kernel
theorem blocks12_228 : ∀ i, 0 ≤ i → i < 228 → node12 i = true := block_join blocks12_216 (fun _ h1 h2 => treeBlockF_at block12_216 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_228 : treeBlockF 228 240 node12 = true := by decide +kernel
theorem blocks12_240 : ∀ i, 0 ≤ i → i < 240 → node12 i = true := block_join blocks12_228 (fun _ h1 h2 => treeBlockF_at block12_228 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_240 : treeBlockF 240 252 node12 = true := by decide +kernel
theorem blocks12_252 : ∀ i, 0 ≤ i → i < 252 → node12 i = true := block_join blocks12_240 (fun _ h1 h2 => treeBlockF_at block12_240 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_252 : treeBlockF 252 264 node12 = true := by decide +kernel
theorem blocks12_264 : ∀ i, 0 ≤ i → i < 264 → node12 i = true := block_join blocks12_252 (fun _ h1 h2 => treeBlockF_at block12_252 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_264 : treeBlockF 264 276 node12 = true := by decide +kernel
theorem blocks12_276 : ∀ i, 0 ≤ i → i < 276 → node12 i = true := block_join blocks12_264 (fun _ h1 h2 => treeBlockF_at block12_264 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_276 : treeBlockF 276 288 node12 = true := by decide +kernel
theorem blocks12_288 : ∀ i, 0 ≤ i → i < 288 → node12 i = true := block_join blocks12_276 (fun _ h1 h2 => treeBlockF_at block12_276 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_288 : treeBlockF 288 300 node12 = true := by decide +kernel
theorem blocks12_300 : ∀ i, 0 ≤ i → i < 300 → node12 i = true := block_join blocks12_288 (fun _ h1 h2 => treeBlockF_at block12_288 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_300 : treeBlockF 300 312 node12 = true := by decide +kernel
theorem blocks12_312 : ∀ i, 0 ≤ i → i < 312 → node12 i = true := block_join blocks12_300 (fun _ h1 h2 => treeBlockF_at block12_300 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_312 : treeBlockF 312 324 node12 = true := by decide +kernel
theorem blocks12_324 : ∀ i, 0 ≤ i → i < 324 → node12 i = true := block_join blocks12_312 (fun _ h1 h2 => treeBlockF_at block12_312 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_324 : treeBlockF 324 336 node12 = true := by decide +kernel
theorem blocks12_336 : ∀ i, 0 ≤ i → i < 336 → node12 i = true := block_join blocks12_324 (fun _ h1 h2 => treeBlockF_at block12_324 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_336 : treeBlockF 336 348 node12 = true := by decide +kernel
theorem blocks12_348 : ∀ i, 0 ≤ i → i < 348 → node12 i = true := block_join blocks12_336 (fun _ h1 h2 => treeBlockF_at block12_336 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_348 : treeBlockF 348 360 node12 = true := by decide +kernel
theorem blocks12_360 : ∀ i, 0 ≤ i → i < 360 → node12 i = true := block_join blocks12_348 (fun _ h1 h2 => treeBlockF_at block12_348 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_360 : treeBlockF 360 372 node12 = true := by decide +kernel
theorem blocks12_372 : ∀ i, 0 ≤ i → i < 372 → node12 i = true := block_join blocks12_360 (fun _ h1 h2 => treeBlockF_at block12_360 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_372 : treeBlockF 372 384 node12 = true := by decide +kernel
theorem blocks12_384 : ∀ i, 0 ≤ i → i < 384 → node12 i = true := block_join blocks12_372 (fun _ h1 h2 => treeBlockF_at block12_372 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_384 : treeBlockF 384 396 node12 = true := by decide +kernel
theorem blocks12_396 : ∀ i, 0 ≤ i → i < 396 → node12 i = true := block_join blocks12_384 (fun _ h1 h2 => treeBlockF_at block12_384 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_396 : treeBlockF 396 408 node12 = true := by decide +kernel
theorem blocks12_408 : ∀ i, 0 ≤ i → i < 408 → node12 i = true := block_join blocks12_396 (fun _ h1 h2 => treeBlockF_at block12_396 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_408 : treeBlockF 408 420 node12 = true := by decide +kernel
theorem blocks12_420 : ∀ i, 0 ≤ i → i < 420 → node12 i = true := block_join blocks12_408 (fun _ h1 h2 => treeBlockF_at block12_408 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_420 : treeBlockF 420 432 node12 = true := by decide +kernel
theorem blocks12_432 : ∀ i, 0 ≤ i → i < 432 → node12 i = true := block_join blocks12_420 (fun _ h1 h2 => treeBlockF_at block12_420 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_432 : treeBlockF 432 444 node12 = true := by decide +kernel
theorem blocks12_444 : ∀ i, 0 ≤ i → i < 444 → node12 i = true := block_join blocks12_432 (fun _ h1 h2 => treeBlockF_at block12_432 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_444 : treeBlockF 444 456 node12 = true := by decide +kernel
theorem blocks12_456 : ∀ i, 0 ≤ i → i < 456 → node12 i = true := block_join blocks12_444 (fun _ h1 h2 => treeBlockF_at block12_444 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_456 : treeBlockF 456 468 node12 = true := by decide +kernel
theorem blocks12_468 : ∀ i, 0 ≤ i → i < 468 → node12 i = true := block_join blocks12_456 (fun _ h1 h2 => treeBlockF_at block12_456 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_468 : treeBlockF 468 480 node12 = true := by decide +kernel
theorem blocks12_480 : ∀ i, 0 ≤ i → i < 480 → node12 i = true := block_join blocks12_468 (fun _ h1 h2 => treeBlockF_at block12_468 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_480 : treeBlockF 480 492 node12 = true := by decide +kernel
theorem blocks12_492 : ∀ i, 0 ≤ i → i < 492 → node12 i = true := block_join blocks12_480 (fun _ h1 h2 => treeBlockF_at block12_480 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_492 : treeBlockF 492 504 node12 = true := by decide +kernel
theorem blocks12_504 : ∀ i, 0 ≤ i → i < 504 → node12 i = true := block_join blocks12_492 (fun _ h1 h2 => treeBlockF_at block12_492 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_504 : treeBlockF 504 516 node12 = true := by decide +kernel
theorem blocks12_516 : ∀ i, 0 ≤ i → i < 516 → node12 i = true := block_join blocks12_504 (fun _ h1 h2 => treeBlockF_at block12_504 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_516 : treeBlockF 516 528 node12 = true := by decide +kernel
theorem blocks12_528 : ∀ i, 0 ≤ i → i < 528 → node12 i = true := block_join blocks12_516 (fun _ h1 h2 => treeBlockF_at block12_516 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_528 : treeBlockF 528 540 node12 = true := by decide +kernel
theorem blocks12_540 : ∀ i, 0 ≤ i → i < 540 → node12 i = true := block_join blocks12_528 (fun _ h1 h2 => treeBlockF_at block12_528 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_540 : treeBlockF 540 552 node12 = true := by decide +kernel
theorem blocks12_552 : ∀ i, 0 ≤ i → i < 552 → node12 i = true := block_join blocks12_540 (fun _ h1 h2 => treeBlockF_at block12_540 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_552 : treeBlockF 552 564 node12 = true := by decide +kernel
theorem blocks12_564 : ∀ i, 0 ≤ i → i < 564 → node12 i = true := block_join blocks12_552 (fun _ h1 h2 => treeBlockF_at block12_552 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_564 : treeBlockF 564 576 node12 = true := by decide +kernel
theorem blocks12_576 : ∀ i, 0 ≤ i → i < 576 → node12 i = true := block_join blocks12_564 (fun _ h1 h2 => treeBlockF_at block12_564 h1 h2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem block12_576 : treeBlockF 576 578 node12 = true := by decide +kernel
theorem blocks12_578 : ∀ i, 0 ≤ i → i < 578 → node12 i = true := block_join blocks12_576 (fun _ h1 h2 => treeBlockF_at block12_576 h1 h2)
theorem lb12 : LowerBin m12 s12 g12 10 :=
  lowerDagF (by decide) (by decide) (by decide) (by decide) known12 sub12 goals12 roots12 blocks12_578

def wg : List Gate := [⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [9, 15]⟩]
theorem legalWitness : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem computesWitness : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) =
  Nat.testBit (4007717024 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

theorem circuitLower : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3938451456)) (11 - 1) := by
  exact lb12

end PEqualNP.Outside.L_meta_123228

theorem PEqualNP.Outside.L_meta_123228 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_123228.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3938451456) 11
    PEqualNP.Outside.L_meta_123228.circuitLower PEqualNP.Outside.L_meta_123228.wg 16 rfl PEqualNP.Outside.L_meta_123228.legalWitness PEqualNP.Outside.L_meta_123228.computesWitness
