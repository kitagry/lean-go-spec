package reservation

func newTestHandler(c Capacity) Handler { return NewMemoryHandler(c) }
