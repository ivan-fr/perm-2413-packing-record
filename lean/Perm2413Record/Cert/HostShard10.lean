import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 477..529 (53 hosts). -/
private theorem h_477 : hostCertOK (hostAt 477) = true := by decide +kernel
private theorem h_478 : hostCertOK (hostAt 478) = true := by decide +kernel
private theorem h_479 : hostCertOK (hostAt 479) = true := by decide +kernel
private theorem h_480 : hostCertOK (hostAt 480) = true := by decide +kernel
private theorem h_481 : hostCertOK (hostAt 481) = true := by decide +kernel
private theorem h_482 : hostCertOK (hostAt 482) = true := by decide +kernel
private theorem h_483 : hostCertOK (hostAt 483) = true := by decide +kernel
private theorem h_484 : hostCertOK (hostAt 484) = true := by decide +kernel
private theorem h_485 : hostCertOK (hostAt 485) = true := by decide +kernel
private theorem h_486 : hostCertOK (hostAt 486) = true := by decide +kernel
private theorem h_487 : hostCertOK (hostAt 487) = true := by decide +kernel
private theorem h_488 : hostCertOK (hostAt 488) = true := by decide +kernel
private theorem h_489 : hostCertOK (hostAt 489) = true := by decide +kernel
private theorem h_490 : hostCertOK (hostAt 490) = true := by decide +kernel
private theorem h_491 : hostCertOK (hostAt 491) = true := by decide +kernel
private theorem h_492 : hostCertOK (hostAt 492) = true := by decide +kernel
private theorem h_493 : hostCertOK (hostAt 493) = true := by decide +kernel
private theorem h_494 : hostCertOK (hostAt 494) = true := by decide +kernel
private theorem h_495 : hostCertOK (hostAt 495) = true := by decide +kernel
private theorem h_496 : hostCertOK (hostAt 496) = true := by decide +kernel
private theorem h_497 : hostCertOK (hostAt 497) = true := by decide +kernel
private theorem h_498 : hostCertOK (hostAt 498) = true := by decide +kernel
private theorem h_499 : hostCertOK (hostAt 499) = true := by decide +kernel
private theorem h_500 : hostCertOK (hostAt 500) = true := by decide +kernel
private theorem h_501 : hostCertOK (hostAt 501) = true := by decide +kernel
private theorem h_502 : hostCertOK (hostAt 502) = true := by decide +kernel
private theorem h_503 : hostCertOK (hostAt 503) = true := by decide +kernel
private theorem h_504 : hostCertOK (hostAt 504) = true := by decide +kernel
private theorem h_505 : hostCertOK (hostAt 505) = true := by decide +kernel
private theorem h_506 : hostCertOK (hostAt 506) = true := by decide +kernel
private theorem h_507 : hostCertOK (hostAt 507) = true := by decide +kernel
private theorem h_508 : hostCertOK (hostAt 508) = true := by decide +kernel
private theorem h_509 : hostCertOK (hostAt 509) = true := by decide +kernel
private theorem h_510 : hostCertOK (hostAt 510) = true := by decide +kernel
private theorem h_511 : hostCertOK (hostAt 511) = true := by decide +kernel
private theorem h_512 : hostCertOK (hostAt 512) = true := by decide +kernel
private theorem h_513 : hostCertOK (hostAt 513) = true := by decide +kernel
private theorem h_514 : hostCertOK (hostAt 514) = true := by decide +kernel
private theorem h_515 : hostCertOK (hostAt 515) = true := by decide +kernel
private theorem h_516 : hostCertOK (hostAt 516) = true := by decide +kernel
private theorem h_517 : hostCertOK (hostAt 517) = true := by decide +kernel
private theorem h_518 : hostCertOK (hostAt 518) = true := by decide +kernel
private theorem h_519 : hostCertOK (hostAt 519) = true := by decide +kernel
private theorem h_520 : hostCertOK (hostAt 520) = true := by decide +kernel
private theorem h_521 : hostCertOK (hostAt 521) = true := by decide +kernel
private theorem h_522 : hostCertOK (hostAt 522) = true := by decide +kernel
private theorem h_523 : hostCertOK (hostAt 523) = true := by decide +kernel
private theorem h_524 : hostCertOK (hostAt 524) = true := by decide +kernel
private theorem h_525 : hostCertOK (hostAt 525) = true := by decide +kernel
private theorem h_526 : hostCertOK (hostAt 526) = true := by decide +kernel
private theorem h_527 : hostCertOK (hostAt 527) = true := by decide +kernel
private theorem h_528 : hostCertOK (hostAt 528) = true := by decide +kernel
private theorem h_529 : hostCertOK (hostAt 529) = true := by decide +kernel

theorem shard10_ok (i : Nat) (hlo : 477 ≤ i) (hhi : i < 530) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 477 < 53 := by omega
  have heq : i = 477 + (i - 477) := by omega
  rw [heq]
  match i - 477, hd with
  | 0, _ => exact h_477
  | 1, _ => exact h_478
  | 2, _ => exact h_479
  | 3, _ => exact h_480
  | 4, _ => exact h_481
  | 5, _ => exact h_482
  | 6, _ => exact h_483
  | 7, _ => exact h_484
  | 8, _ => exact h_485
  | 9, _ => exact h_486
  | 10, _ => exact h_487
  | 11, _ => exact h_488
  | 12, _ => exact h_489
  | 13, _ => exact h_490
  | 14, _ => exact h_491
  | 15, _ => exact h_492
  | 16, _ => exact h_493
  | 17, _ => exact h_494
  | 18, _ => exact h_495
  | 19, _ => exact h_496
  | 20, _ => exact h_497
  | 21, _ => exact h_498
  | 22, _ => exact h_499
  | 23, _ => exact h_500
  | 24, _ => exact h_501
  | 25, _ => exact h_502
  | 26, _ => exact h_503
  | 27, _ => exact h_504
  | 28, _ => exact h_505
  | 29, _ => exact h_506
  | 30, _ => exact h_507
  | 31, _ => exact h_508
  | 32, _ => exact h_509
  | 33, _ => exact h_510
  | 34, _ => exact h_511
  | 35, _ => exact h_512
  | 36, _ => exact h_513
  | 37, _ => exact h_514
  | 38, _ => exact h_515
  | 39, _ => exact h_516
  | 40, _ => exact h_517
  | 41, _ => exact h_518
  | 42, _ => exact h_519
  | 43, _ => exact h_520
  | 44, _ => exact h_521
  | 45, _ => exact h_522
  | 46, _ => exact h_523
  | 47, _ => exact h_524
  | 48, _ => exact h_525
  | 49, _ => exact h_526
  | 50, _ => exact h_527
  | 51, _ => exact h_528
  | 52, _ => exact h_529
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
