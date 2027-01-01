module
public import Std
@[expose] public section
namespace Six
abbrev I := Fin 8
abbrev Mat := I → I → Int
def vec (a b c d e f g h : Int) (i : I) : Int :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
def dot (a b : I → Int) : Int :=
  a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4 + a 5*b 5 + a 6*b 6 + a 7*b 7
def mul (A B : Mat) (i j : I) := dot (A i) (fun k => B k j)
def scale (i : I) : Int := if i.val < 6 then 360 else 90
set_option maxHeartbeats 4000000

def colJet (i : I) : I → Int :=
  match i.val with
  | 0 => vec 124 60 4 0 0 0 0 (-8)
  | 1 => vec 224 576 128 4 0 0 0 64
  | 2 => vec 636 764 140 4 0 0 0 68
  | 3 => vec 4988 12860 4716 332 4 0 0 (-546)
  | 4 => vec 50528 299104 202720 26816 768 4 0 7248
  | 5 => vec 172 68 4 0 0 0 8 0
  | 6 => vec 19696 27984 7248 400 4 0 (-144) 0
  | _ => vec 39340 40772 8876 436 4 0 546 0
def colInv (i : I) : I → Int :=
  match i.val with
  | 0 => vec (-30498) (-4023) (-2355) (-318) 0 (-3591) 210 108
  | 1 => vec 183547 24242 14130 1912 0 21819 (-1260) (-652)
  | 2 => vec (-1825501) (-241301) (-140265) (-19006) 0 (-218172) 12510 6496
  | 3 => vec 33835744 4475234 2596200 352144 0 4058328 (-231600) (-120544)
  | 4 => vec (-1209390160) (-160034600) (-92693520) (-12582880) 0 (-145437240) 8270730 4312240
  | 5 => vec 84560962432 11194067792 6475220640 879575632 90 10189700544 (-577884240) (-301708672)
  | 6 => vec 2077 272 165 22 0 219 (-15) (-7)
  | _ => vec (-2228) (-298) (-165) (-23) 0 (-276) 15 8
theorem colCheck : ∀ i j : I, mul colInv colJet i j = (if j = i then scale i else 0) := by decide +kernel
def colStep0 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 10 2 0 0 0 0 0 6
  | 1 => vec (-8) 16 2 0 0 0 0 (-46)
  | 2 => vec 128 80 40 2 0 0 0 536
  | 3 => vec (-2048) 256 576 96 2 0 0 (-11184)
  | 4 => vec 65536 0 7168 3584 224 2 0 439552
  | 5 => vec (-4194304) 0 65536 131072 20480 512 0 (-33271808)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
def colStep1 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 14 2 0 0 0 0 6 0
  | 1 => vec 16 24 2 0 0 0 (-26) 0
  | 2 => vec 192 208 56 2 0 0 216 0
  | 3 => vec (-2048) 1536 1216 128 2 0 (-3536) 0
  | 4 => vec 65536 8192 25600 6656 288 2 114944 0
  | 5 => vec (-4194304) 0 524288 360448 34816 640 (-7442432) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
def rowJet (i : I) : I → Int :=
  match i.val with
  | 0 => vec 124 60 4 0 0 0 0 (-12)
  | 1 => vec 224 576 128 4 0 0 0 96
  | 2 => vec 636 764 140 4 0 0 0 90
  | 3 => vec 4988 12860 4716 332 4 0 0 (-729)
  | 4 => vec 50528 299104 202720 26816 768 4 0 9960
  | 5 => vec 172 68 4 0 0 0 12 0
  | 6 => vec 19696 27984 7248 400 4 0 (-168) 0
  | _ => vec 39340 40772 8876 436 4 0 729 0
def rowInv (i : I) : I → Int :=
  match i.val with
  | 0 => vec (-64938) (-8583) (-4995) (-678) 0 (-7551) 450 228
  | 1 => vec 391395 51810 29970 4080 0 46035 (-2700) (-1380)
  | 2 => vec (-3911229) (-518229) (-298665) (-40734) 0 (-463068) 26910 13824
  | 3 => vec 72862752 9660642 5553000 758352 0 8664984 (-500400) (-257952)
  | 4 => vec (-2616875088) (-347141928) (-199138320) (-27223008) 0 (-312225336) 17947530 9275568
  | 5 => vec 183786939264 24390363984 13968934560 1911161424 90 21984067008 (-1259130960) (-652047744)
  | 6 => vec 4154 544 330 44 0 438 (-30) (-14)
  | _ => vec (-4456) (-596) (-330) (-46) 0 (-552) 30 16
theorem rowCheck : ∀ i j : I, mul rowInv rowJet i j = (if j = i then scale i else 0) := by decide +kernel
def rowStep0 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 10 2 0 0 0 0 0 6
  | 1 => vec (-8) 16 2 0 0 0 0 (-48)
  | 2 => vec 128 80 40 2 0 0 0 576
  | 3 => vec (-2048) 256 576 96 2 0 0 (-12288)
  | 4 => vec 65536 0 7168 3584 224 2 0 491520
  | 5 => vec (-4194304) 0 65536 131072 20480 512 0 (-37748736)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
def rowStep1 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 14 2 0 0 0 0 6 0
  | 1 => vec 16 24 2 0 0 0 (-24) 0
  | 2 => vec 192 208 56 2 0 0 192 0
  | 3 => vec (-2048) 1536 1216 128 2 0 (-3072) 0
  | 4 => vec 65536 8192 25600 6656 288 2 98304 0
  | 5 => vec (-4194304) 0 524288 360448 34816 640 (-6291456) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
def colStep0p2 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 84 52 4 0 0 0 0 (-38)
  | 1 => vec 48 400 112 4 0 0 0 334
  | 2 => vec 1664 5248 2912 272 4 0 0 (-4376)
  | 3 => vec (-14336) 70656 93184 17536 640 4 0 101296
  | 4 => vec 524288 1622016 4087808 1423360 98304 1472 0 (-4371712)
  | 5 => vec (-1107296256) 30408704 258473984 153223168 15335424 303104 0 (-9455816704)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 1
theorem colStep0p2Check : ∀ i k : I, mul colStep0 colStep0 i k = colStep0p2 i k := by decide +kernel
def colStep0p3 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 936 1320 264 8 0 0 0 294
  | 1 => vec 3424 16480 7584 608 8 0 0 (-3150)
  | 2 => vec 52480 389888 312320 46272 1440 8 0 49944
  | 3 => vec 471040 13045760 18819072 4687872 260352 3328 0 (-1387440)
  | 4 => vec (-2131099648) 718405632 1787723776 690077696 55013376 950272 0 (-19561270016)
  | 5 => vec (-558320582656) 58174996480 228444864512 109916979200 9949151232 185860096 0 (-4917794418688)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
theorem colStep0p3Check : ∀ i k : I, mul colStep0 colStep0p2 i k = colStep0p3 i k := by decide +kernel
theorem colWord0 : ∀ k : I, mul colStep1 colStep0 0 k = 1 * colJet 0 k := by decide +kernel
theorem colWord1 : ∀ k : I, mul colStep1 colStep0 1 k = 1 * colJet 1 k := by decide +kernel
theorem colWord2 : ∀ k : I, mul colStep1 colStep0p2 0 k = 2 * colJet 2 k := by decide +kernel
theorem colWord3 : ∀ k : I, mul colStep1 colStep0p3 0 k = 4 * colJet 3 k := by decide +kernel
theorem colWord4 : ∀ k : I, mul colStep1 colStep0p3 1 k = 4 * colJet 4 k := by decide +kernel
def colStep1p2 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 228 76 4 0 0 0 38 0
  | 1 => vec 992 1024 160 4 0 0 (-122) 0
  | 2 => vec 12672 20096 5984 368 4 0 984 0
  | 3 => vec 98304 498688 278016 32128 832 4 (-15824) 0
  | 4 => vec 2818048 18235392 17965056 3540992 165888 1856 508160 0
  | 5 => vec (-1098907648) 939524096 1694498816 509607936 33030144 479232 (-1955172352) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
theorem colStep1p2Check : ∀ i k : I, mul colStep1 colStep1 i k = colStep1p2 i k := by decide +kernel
def colStep1p3 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 5176 3112 376 8 0 0 294 0
  | 1 => vec 52800 65984 15872 832 8 0 (-378) 0
  | 2 => vec 1156352 2350336 925184 85696 1888 8 5592 0
  | 3 => vec 34684928 126156800 79030272 11648000 443136 4224 (-81360) 0
  | 4 => vec (-384434176) 10977935360 10568171520 2262319104 119476224 1519616 (-3842522880) 0
  | 5 => vec (-564066779136) 1426147246080 1813281505280 461205667840 27216838656 372768768 (-1238972862464) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
theorem colStep1p3Check : ∀ i k : I, mul colStep1 colStep1p2 i k = colStep1p3 i k := by decide +kernel
theorem colWord5 : ∀ k : I, mul colStep0 colStep1 0 k = 1 * colJet 5 k := by decide +kernel
theorem colWord6 : ∀ k : I, mul colStep0 colStep1p2 1 k = 2 * colJet 6 k := by decide +kernel
theorem colWord7 : ∀ k : I, mul colStep0 colStep1p3 0 k = 4 * colJet 7 k := by decide +kernel
def rowStep0p2 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 84 52 4 0 0 0 0 (-42)
  | 1 => vec 48 400 112 4 0 0 0 384
  | 2 => vec 1664 5248 2912 272 4 0 0 (-5184)
  | 3 => vec (-14336) 70656 93184 17536 640 4 0 122880
  | 4 => vec 524288 1622016 4087808 1423360 98304 1472 0 (-5406720)
  | 5 => vec (-1107296256) 30408704 258473984 153223168 15335424 303104 0 (-10821304320)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 1
theorem rowStep0p2Check : ∀ i k : I, mul rowStep0 rowStep0 i k = rowStep0p2 i k := by decide +kernel
def rowStep0p3 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 936 1320 264 8 0 0 0 354
  | 1 => vec 3424 16480 7584 608 8 0 0 (-3936)
  | 2 => vec 52480 389888 312320 46272 1440 8 0 64320
  | 3 => vec 471040 13045760 18819072 4687872 260352 3328 0 (-1830912)
  | 4 => vec (-2131099648) 718405632 1787723776 690077696 55013376 950272 0 (-22452731904)
  | 5 => vec (-558320582656) 58174996480 228444864512 109916979200 9949151232 185860096 0 (-5635332636672)
  | 6 => vec 0 0 0 0 0 0 0 0
  | _ => vec 0 0 0 0 0 0 0 (-1)
theorem rowStep0p3Check : ∀ i k : I, mul rowStep0 rowStep0p2 i k = rowStep0p3 i k := by decide +kernel
theorem rowWord0 : ∀ k : I, mul rowStep1 rowStep0 0 k = 1 * rowJet 0 k := by decide +kernel
theorem rowWord1 : ∀ k : I, mul rowStep1 rowStep0 1 k = 1 * rowJet 1 k := by decide +kernel
theorem rowWord2 : ∀ k : I, mul rowStep1 rowStep0p2 0 k = 2 * rowJet 2 k := by decide +kernel
theorem rowWord3 : ∀ k : I, mul rowStep1 rowStep0p3 0 k = 4 * rowJet 3 k := by decide +kernel
theorem rowWord4 : ∀ k : I, mul rowStep1 rowStep0p3 1 k = 4 * rowJet 4 k := by decide +kernel
def rowStep1p2 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 228 76 4 0 0 0 42 0
  | 1 => vec 992 1024 160 4 0 0 (-120) 0
  | 2 => vec 12672 20096 5984 368 4 0 960 0
  | 3 => vec 98304 498688 278016 32128 832 4 (-15360) 0
  | 4 => vec 2818048 18235392 17965056 3540992 165888 1856 491520 0
  | 5 => vec (-1098907648) 939524096 1694498816 509607936 33030144 479232 (-1642070016) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
theorem rowStep1p2Check : ∀ i k : I, mul rowStep1 rowStep1 i k = rowStep1p2 i k := by decide +kernel
def rowStep1p3 (i : I) : I → Int :=
  match i.val with
  | 0 => vec 5176 3112 376 8 0 0 354 0
  | 1 => vec 52800 65984 15872 832 8 0 (-312) 0
  | 2 => vec 1156352 2350336 925184 85696 1888 8 6336 0
  | 3 => vec 34684928 126156800 79030272 11648000 443136 4224 (-89088) 0
  | 4 => vec (-384434176) 10977935360 10568171520 2262319104 119476224 1519616 (-3218374656) 0
  | 5 => vec (-564066779136) 1426147246080 1813281505280 461205667840 27216838656 372768768 (-1039027666944) 0
  | 6 => vec 0 0 0 0 0 0 1 0
  | _ => vec 0 0 0 0 0 0 0 0
theorem rowStep1p3Check : ∀ i k : I, mul rowStep1 rowStep1p2 i k = rowStep1p3 i k := by decide +kernel
theorem rowWord5 : ∀ k : I, mul rowStep0 rowStep1 0 k = 1 * rowJet 5 k := by decide +kernel
theorem rowWord6 : ∀ k : I, mul rowStep0 rowStep1p2 1 k = 2 * rowJet 6 k := by decide +kernel
theorem rowWord7 : ∀ k : I, mul rowStep0 rowStep1p3 0 k = 4 * rowJet 7 k := by decide +kernel
end Six
