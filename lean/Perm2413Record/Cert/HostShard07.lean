import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 318..370 (53 hosts). -/
private theorem h_318 : hostCertOK (hostAt 318) = true := by decide +kernel
private theorem h_319 : hostCertOK (hostAt 319) = true := by decide +kernel
private theorem h_320 : hostCertOK (hostAt 320) = true := by decide +kernel
private theorem h_321 : hostCertOK (hostAt 321) = true := by decide +kernel
private theorem h_322 : hostCertOK (hostAt 322) = true := by decide +kernel
private theorem h_323 : hostCertOK (hostAt 323) = true := by decide +kernel
private theorem h_324 : hostCertOK (hostAt 324) = true := by decide +kernel
private theorem h_325 : hostCertOK (hostAt 325) = true := by decide +kernel
private theorem h_326 : hostCertOK (hostAt 326) = true := by decide +kernel
private theorem h_327 : hostCertOK (hostAt 327) = true := by decide +kernel
private theorem h_328 : hostCertOK (hostAt 328) = true := by decide +kernel
private theorem h_329 : hostCertOK (hostAt 329) = true := by decide +kernel
private theorem h_330 : hostCertOK (hostAt 330) = true := by decide +kernel
private theorem h_331 : hostCertOK (hostAt 331) = true := by decide +kernel
private theorem h_332 : hostCertOK (hostAt 332) = true := by decide +kernel
private theorem h_333 : hostCertOK (hostAt 333) = true := by decide +kernel
private theorem h_334 : hostCertOK (hostAt 334) = true := by decide +kernel
private theorem h_335 : hostCertOK (hostAt 335) = true := by decide +kernel
private theorem h_336 : hostCertOK (hostAt 336) = true := by decide +kernel
private theorem h_337 : hostCertOK (hostAt 337) = true := by decide +kernel
private theorem h_338 : hostCertOK (hostAt 338) = true := by decide +kernel
private theorem h_339 : hostCertOK (hostAt 339) = true := by decide +kernel
private theorem h_340 : hostCertOK (hostAt 340) = true := by decide +kernel
private theorem h_341 : hostCertOK (hostAt 341) = true := by decide +kernel
private theorem h_342 : hostCertOK (hostAt 342) = true := by decide +kernel
private theorem h_343 : hostCertOK (hostAt 343) = true := by decide +kernel
private theorem h_344 : hostCertOK (hostAt 344) = true := by decide +kernel
private theorem h_345 : hostCertOK (hostAt 345) = true := by decide +kernel
private theorem h_346 : hostCertOK (hostAt 346) = true := by decide +kernel
private theorem h_347 : hostCertOK (hostAt 347) = true := by decide +kernel
private theorem h_348 : hostCertOK (hostAt 348) = true := by decide +kernel
private theorem h_349 : hostCertOK (hostAt 349) = true := by decide +kernel
private theorem h_350 : hostCertOK (hostAt 350) = true := by decide +kernel
private theorem h_351 : hostCertOK (hostAt 351) = true := by decide +kernel
private theorem h_352 : hostCertOK (hostAt 352) = true := by decide +kernel
private theorem h_353 : hostCertOK (hostAt 353) = true := by decide +kernel
private theorem h_354 : hostCertOK (hostAt 354) = true := by decide +kernel
private theorem h_355 : hostCertOK (hostAt 355) = true := by decide +kernel
private theorem h_356 : hostCertOK (hostAt 356) = true := by decide +kernel
private theorem h_357 : hostCertOK (hostAt 357) = true := by decide +kernel
private theorem h_358 : hostCertOK (hostAt 358) = true := by decide +kernel
private theorem h_359 : hostCertOK (hostAt 359) = true := by decide +kernel
private theorem h_360 : hostCertOK (hostAt 360) = true := by decide +kernel
private theorem h_361 : hostCertOK (hostAt 361) = true := by decide +kernel
private theorem h_362 : hostCertOK (hostAt 362) = true := by decide +kernel
private theorem h_363 : hostCertOK (hostAt 363) = true := by decide +kernel
private theorem h_364 : hostCertOK (hostAt 364) = true := by decide +kernel
private theorem h_365 : hostCertOK (hostAt 365) = true := by decide +kernel
private theorem h_366 : hostCertOK (hostAt 366) = true := by decide +kernel
private theorem h_367 : hostCertOK (hostAt 367) = true := by decide +kernel
private theorem h_368 : hostCertOK (hostAt 368) = true := by decide +kernel
private theorem h_369 : hostCertOK (hostAt 369) = true := by decide +kernel
private theorem h_370 : hostCertOK (hostAt 370) = true := by decide +kernel

theorem shard07_ok (i : Nat) (hlo : 318 ≤ i) (hhi : i < 371) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 318 < 53 := by omega
  have heq : i = 318 + (i - 318) := by omega
  rw [heq]
  match i - 318, hd with
  | 0, _ => exact h_318
  | 1, _ => exact h_319
  | 2, _ => exact h_320
  | 3, _ => exact h_321
  | 4, _ => exact h_322
  | 5, _ => exact h_323
  | 6, _ => exact h_324
  | 7, _ => exact h_325
  | 8, _ => exact h_326
  | 9, _ => exact h_327
  | 10, _ => exact h_328
  | 11, _ => exact h_329
  | 12, _ => exact h_330
  | 13, _ => exact h_331
  | 14, _ => exact h_332
  | 15, _ => exact h_333
  | 16, _ => exact h_334
  | 17, _ => exact h_335
  | 18, _ => exact h_336
  | 19, _ => exact h_337
  | 20, _ => exact h_338
  | 21, _ => exact h_339
  | 22, _ => exact h_340
  | 23, _ => exact h_341
  | 24, _ => exact h_342
  | 25, _ => exact h_343
  | 26, _ => exact h_344
  | 27, _ => exact h_345
  | 28, _ => exact h_346
  | 29, _ => exact h_347
  | 30, _ => exact h_348
  | 31, _ => exact h_349
  | 32, _ => exact h_350
  | 33, _ => exact h_351
  | 34, _ => exact h_352
  | 35, _ => exact h_353
  | 36, _ => exact h_354
  | 37, _ => exact h_355
  | 38, _ => exact h_356
  | 39, _ => exact h_357
  | 40, _ => exact h_358
  | 41, _ => exact h_359
  | 42, _ => exact h_360
  | 43, _ => exact h_361
  | 44, _ => exact h_362
  | 45, _ => exact h_363
  | 46, _ => exact h_364
  | 47, _ => exact h_365
  | 48, _ => exact h_366
  | 49, _ => exact h_367
  | 50, _ => exact h_368
  | 51, _ => exact h_369
  | 52, _ => exact h_370
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
