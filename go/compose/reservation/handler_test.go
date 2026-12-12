package reservation

func newTestHandler(pay PaymentClient) Handler { return NewMemory(pay) }
