import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 530..582 (53 hosts). -/
private theorem h_530 : hostCertOK (hostAt 530) = true := by decide +kernel
private theorem h_531 : hostCertOK (hostAt 531) = true := by decide +kernel
private theorem h_532 : hostCertOK (hostAt 532) = true := by decide +kernel
private theorem h_533 : hostCertOK (hostAt 533) = true := by decide +kernel
private theorem h_534 : hostCertOK (hostAt 534) = true := by decide +kernel
private theorem h_535 : hostCertOK (hostAt 535) = true := by decide +kernel
private theorem h_536 : hostCertOK (hostAt 536) = true := by decide +kernel
private theorem h_537 : hostCertOK (hostAt 537) = true := by decide +kernel
private theorem h_538 : hostCertOK (hostAt 538) = true := by decide +kernel
private theorem h_539 : hostCertOK (hostAt 539) = true := by decide +kernel
private theorem h_540 : hostCertOK (hostAt 540) = true := by decide +kernel
private theorem h_541 : hostCertOK (hostAt 541) = true := by decide +kernel
private theorem h_542 : hostCertOK (hostAt 542) = true := by decide +kernel
private theorem h_543 : hostCertOK (hostAt 543) = true := by decide +kernel
private theorem h_544 : hostCertOK (hostAt 544) = true := by decide +kernel
private theorem h_545 : hostCertOK (hostAt 545) = true := by decide +kernel
private theorem h_546 : hostCertOK (hostAt 546) = true := by decide +kernel
private theorem h_547 : hostCertOK (hostAt 547) = true := by decide +kernel
private theorem h_548 : hostCertOK (hostAt 548) = true := by decide +kernel
private theorem h_549 : hostCertOK (hostAt 549) = true := by decide +kernel
private theorem h_550 : hostCertOK (hostAt 550) = true := by decide +kernel
private theorem h_551 : hostCertOK (hostAt 551) = true := by decide +kernel
private theorem h_552 : hostCertOK (hostAt 552) = true := by decide +kernel
private theorem h_553 : hostCertOK (hostAt 553) = true := by decide +kernel
private theorem h_554 : hostCertOK (hostAt 554) = true := by decide +kernel
private theorem h_555 : hostCertOK (hostAt 555) = true := by decide +kernel
private theorem h_556 : hostCertOK (hostAt 556) = true := by decide +kernel
private theorem h_557 : hostCertOK (hostAt 557) = true := by decide +kernel
private theorem h_558 : hostCertOK (hostAt 558) = true := by decide +kernel
private theorem h_559 : hostCertOK (hostAt 559) = true := by decide +kernel
private theorem h_560 : hostCertOK (hostAt 560) = true := by decide +kernel
private theorem h_561 : hostCertOK (hostAt 561) = true := by decide +kernel
private theorem h_562 : hostCertOK (hostAt 562) = true := by decide +kernel
private theorem h_563 : hostCertOK (hostAt 563) = true := by decide +kernel
private theorem h_564 : hostCertOK (hostAt 564) = true := by decide +kernel
private theorem h_565 : hostCertOK (hostAt 565) = true := by decide +kernel
private theorem h_566 : hostCertOK (hostAt 566) = true := by decide +kernel
private theorem h_567 : hostCertOK (hostAt 567) = true := by decide +kernel
private theorem h_568 : hostCertOK (hostAt 568) = true := by decide +kernel
private theorem h_569 : hostCertOK (hostAt 569) = true := by decide +kernel
private theorem h_570 : hostCertOK (hostAt 570) = true := by decide +kernel
private theorem h_571 : hostCertOK (hostAt 571) = true := by decide +kernel
private theorem h_572 : hostCertOK (hostAt 572) = true := by decide +kernel
private theorem h_573 : hostCertOK (hostAt 573) = true := by decide +kernel
private theorem h_574 : hostCertOK (hostAt 574) = true := by decide +kernel
private theorem h_575 : hostCertOK (hostAt 575) = true := by decide +kernel
private theorem h_576 : hostCertOK (hostAt 576) = true := by decide +kernel
private theorem h_577 : hostCertOK (hostAt 577) = true := by decide +kernel
private theorem h_578 : hostCertOK (hostAt 578) = true := by decide +kernel
private theorem h_579 : hostCertOK (hostAt 579) = true := by decide +kernel
private theorem h_580 : hostCertOK (hostAt 580) = true := by decide +kernel
private theorem h_581 : hostCertOK (hostAt 581) = true := by decide +kernel
private theorem h_582 : hostCertOK (hostAt 582) = true := by decide +kernel

theorem shard11_ok (i : Nat) (hlo : 530 ≤ i) (hhi : i < 583) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 530 < 53 := by omega
  have heq : i = 530 + (i - 530) := by omega
  rw [heq]
  match i - 530, hd with
  | 0, _ => exact h_530
  | 1, _ => exact h_531
  | 2, _ => exact h_532
  | 3, _ => exact h_533
  | 4, _ => exact h_534
  | 5, _ => exact h_535
  | 6, _ => exact h_536
  | 7, _ => exact h_537
  | 8, _ => exact h_538
  | 9, _ => exact h_539
  | 10, _ => exact h_540
  | 11, _ => exact h_541
  | 12, _ => exact h_542
  | 13, _ => exact h_543
  | 14, _ => exact h_544
  | 15, _ => exact h_545
  | 16, _ => exact h_546
  | 17, _ => exact h_547
  | 18, _ => exact h_548
  | 19, _ => exact h_549
  | 20, _ => exact h_550
  | 21, _ => exact h_551
  | 22, _ => exact h_552
  | 23, _ => exact h_553
  | 24, _ => exact h_554
  | 25, _ => exact h_555
  | 26, _ => exact h_556
  | 27, _ => exact h_557
  | 28, _ => exact h_558
  | 29, _ => exact h_559
  | 30, _ => exact h_560
  | 31, _ => exact h_561
  | 32, _ => exact h_562
  | 33, _ => exact h_563
  | 34, _ => exact h_564
  | 35, _ => exact h_565
  | 36, _ => exact h_566
  | 37, _ => exact h_567
  | 38, _ => exact h_568
  | 39, _ => exact h_569
  | 40, _ => exact h_570
  | 41, _ => exact h_571
  | 42, _ => exact h_572
  | 43, _ => exact h_573
  | 44, _ => exact h_574
  | 45, _ => exact h_575
  | 46, _ => exact h_576
  | 47, _ => exact h_577
  | 48, _ => exact h_578
  | 49, _ => exact h_579
  | 50, _ => exact h_580
  | 51, _ => exact h_581
  | 52, _ => exact h_582
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
